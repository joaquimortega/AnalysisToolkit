#!/usr/bin/env bash
# Tests of make_challenge.py, ChallengeDeps.lean and check_constants.sh: one module of `Cases/` for each fault that a
# paper found. For each one the challenge file is generated and built, and its constants are compared.
#   tests/scripts/run_challenge.sh [SCRIPTS [CASE…]]     (default: the folder consumer/ and all the cases)
# With the scripts of v0.5.0 the cases HidingLines, HidingNothing, HidingSame, HidingIn, NotationVariable
# and WithoutSimp fail.
# With the scripts of v0.4.0 also the cases Also, NonModule, Without and WithoutPlain fail.
# With the scripts of v0.3.0 all the cases fail except LocalInstance: they dropped the attribute of a private local
# instance, and versions of some projects kept it without the instance. It works in scratch/, with the packages of
# v0.3.0; one to three minutes for all the cases, with JOBS (default 4) processes of about 2 GB.
set -uo pipefail
top="$(cd "$(dirname "$0")/../.." && pwd)"; scripts="$(cd "${1:-$top/consumer}" && pwd)"; shift
dir="$top/scratch/test-challenge-$(echo "$scripts" | md5sum | cut -c1-6)"; mkdir -p "$dir"; rm -rf "$dir"/{Cases,comparator,scripts}
cp -r "$top"/tests/scripts/{Cases,comparator,lakefile.toml} "$top/lean-toolchain" "$dir"; cp -r "$scripts" "$dir/scripts"; cd "$dir"
export PROJECT="$(basename "$dir")" TOP="$top"
"$top/consumer/setup_packages.sh" v0.3.0 > /dev/null
[ $# -gt 0 ] || set -- $(ls comparator | sed -n 's/^\([A-Za-z]*\)\.json$/\1/p')
rm -f ./*Challenge.lean ./*Solution.lean ./*.log
"$top/consumer/lbuild" $(printf 'Cases.%s ' "$@") > build.log 2>&1 || { grep -A5 '^error' build.log | head -20; echo "the cases do not build"; exit 1; }
each() { printf '%s\n' "${cases[@]}" | xargs -P "${JOBS:-4}" -I{} bash -c "$1" _ {}; }
echo "# cases built after $SECONDS s"; cases=("$@")
each 'systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0 python3 scripts/make_challenge.py "comparator/$1.json" > "$1.log" 2>&1 || echo "GENERATOR FAILED" >> "$1.log"'
# A challenge file that does not build does not stop the others.
echo "# generated after $SECONDS s"; "$top/consumer/lbuild" $(for c in "$@"; do [ -f "${c}Challenge.lean" ] && echo "${c}Challenge ${c}Solution"; done) > build2.log 2>&1
echo "# built after $SECONDS s"; each '[ -f "$1Challenge.lean" ] && PROJECT="$PROJECT-$1" scripts/check_constants.sh "comparator/$1.json" >> "$1.log" 2>&1 || echo "CHECK FAILED" >> "$1.log"'
echo "# $SECONDS s"; bad=0
for c in "$@"; do
  # The fields of a structure are not lemmas: they are not in the list of the copied lemmas.
  if grep -q FAILED "$c.log" || grep -q '^  Cases.Bounded' "$c.log"; then
    bad=1; echo "FAIL  $c: $({ grep -h "^error: ${c}Challenge" build2.log; grep -v 'up to date\|FAILED' "$c.log"; } | head -1 | cut -c1-160)"
  else echo "ok    $c"; fi
done
exit $bad
