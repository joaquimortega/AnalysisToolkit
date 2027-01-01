#!/usr/bin/env bash
# Squash-merge a task branch into the present branch: merge, build, check the statements, and ONLY THEN commit.
# Usage, from the root of the paper or of a worktree:
#   scripts/merge_impl.sh [--continue] [--accept-statements] NAME "commit message" [PREFIX]
#   (branch PREFIX/NAME, worktree ../wt-<paper>/NAME; default prefix: impl)
# If there is a conflict, the build fails or a public statement changed, nothing is committed: the merge stays in the
# folder. Correct it there, `git add` new files, and run the same command with --continue; or undo it with
# `git reset --merge`. --accept-statements: the changed statements that were listed are intended.
# REF is the commit with the reviewed statements (default: scaffold-reviewed); before it exists they are not compared. The
# worktree and the branch are removed only after the commit.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cont=0; accept=0
while :; do case "${1:-}" in --continue) cont=1; shift;; --accept-statements) accept=1; shift;; *) break;; esac; done
t="${1:?usage: merge_impl.sh [--continue] [--accept-statements] NAME MESSAGE [PREFIX]}"; msg="${2:?commit message}"; prefix="${3:-impl}"
branch="$prefix/$t"; lib="$(python3 "$here/project.py" root)"; ref="${REF:-scaffold-reviewed}"
# The name of the paper is that of its main folder, also when the script runs in a worktree.
paper="$(git rev-parse --path-format=absolute --git-common-dir | xargs dirname)"
wt="$(dirname "$paper")/wt-$(basename "$paper")/$t"
squash="$(git rev-parse --git-path SQUASH_MSG)"   # git keeps it from the merge until the commit
"$here/set_identity.sh"
git rev-parse -q --verify "$branch^{commit}" > /dev/null || { echo "no branch $branch"; exit 1; }
if [ -d "$wt" ] && [ -n "$(git -C "$wt" status --porcelain)" ]; then
  echo "REFUSED: $wt has changes that are not committed:"; git -C "$wt" status --short; exit 1; fi
stop() { echo "NOT COMMITTED: $1"
  echo "correct it in this folder and run the same command with --continue, or undo the merge with: git reset --merge"; exit 1; }
if [ $cont = 0 ]; then
  [ -z "$(git status --porcelain --untracked-files=no)" ] || { echo "REFUSED: there are changes that are not committed"; exit 1; }
  echo "== files changed:"; git diff --stat "HEAD...$branch"
  if git diff --name-only "HEAD...$branch" | grep -E '^(literature|fixed|STATE\.md|scratch)(/|$)'; then
    echo "REFUSED: the branch has files that stay local"; exit 1; fi
  if ! git merge -q --squash "$branch"; then
    # Two branches that add modules change the same lines of the root file, which is generated.
    if [ "$(git diff --name-only --diff-filter=U)" = "$lib.lean" ]; then git checkout -q --ours -- "$lib.lean"
    else stop "conflict in $(git diff --name-only --diff-filter=U | tr '\n' ' ')"; fi
  fi
else
  [ -f "$squash" ] || { echo "REFUSED: there is no merge to continue here"; exit 1; }
  if git grep -nE '^(<<<<<<<|>>>>>>>)( |$)' -- '*.lean' '*.md' '*.py' '*.sh' '*.toml' '*.json' '*.yaml'; then stop "there are conflict marks"; fi
  git add -u
fi
new="$(git ls-files --others --exclude-standard -- "$lib")"
[ -z "$new" ] || stop "these files are in the library and not in git (git add, or move them): $(tr '\n' ' ' <<< "$new")"
python3 "$here/gen_root.py" "$lib"; git add "$lib.lean"
log="$(mktemp)"; trap 'rm -f "$log"' EXIT; ok=1
"$here/lbuild" "$lib" > "$log" 2>&1 || ok=0
grep -v 'declaration uses .sorry.' "$log" | grep -iE '^(warning|error)' | head -20 || true
tail -1 "$log"
[ $ok = 1 ] || stop "the build failed"
# The statements are compared with the present branch: changes that it has already, such as those of the quality pass, were
# accepted before, and would hide a new one. A statement that goes back to the one of REF is not a change either.
if git rev-parse -q --verify "$ref^{commit}" > /dev/null; then
  python3 "$here/check_statements.py" HEAD > "$log" 2>&1 || python3 "$here/check_statements.py" "$ref" > /dev/null 2>&1 || ok=$accept
  echo "== statements, compared with the branch before the merge:"; head -60 "$log"
  [ "$(wc -l < "$log")" -le 60 ] || echo "… all of them: python3 scripts/check_statements.py HEAD"
else echo "statements not compared: there is no $ref"; fi
python3 "$here/check_binders.py" "$lib" | tail -1
echo "remaining sorries: $(grep -rw --include='*.lean' sorry "$lib" | wc -l)"
[ $ok = 1 ] || stop "this merge changes public statements (add --accept-statements if that is intended)"
# What is committed is what was built.
git diff --quiet || stop "files changed here during the build: $(git diff --name-only | tr '\n' ' ')"
git commit -q -m "$msg

Co-Authored-By: ${COAUTHOR:-Claude Opus 5.6 <noreply@anthropic.com>}"
if [ -d "$wt" ]; then git worktree remove --force "$wt"; fi
git branch -q -D "$branch"
git log -1 --format='committed %h %s'
