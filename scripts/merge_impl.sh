#!/usr/bin/env bash
# Squash-merge a task branch into main, add its modules to AnalysisToolkit.lean and build.
# Usage: scripts/merge_impl.sh <task-name> "<commit message>" [branch-prefix]
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"; cd "$root"
t="$1"; msg="$2"; prefix="${3:-impl}"
git diff --stat "main...$prefix/$t"
git merge -q --squash "$prefix/$t"
python3 scripts/gen_root.py; git add AnalysisToolkit.lean
git commit -q -m "$msg

Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>"
log=$(mktemp); scripts/lbuild >"$log" 2>&1 || true
grep -E "warning|error" "$log" | head -20 || true; tail -1 "$log"; rm -f "$log"
python3 consumer/check_binders.py AnalysisToolkit | tail -1
