#!/usr/bin/env bash
# Everything that must hold before a tag: clean build without warnings, no sorry, only the standard
# axioms, complete index, no linter suppressed, nothing uncommitted.
set -uo pipefail
cd "$(dirname "$0")/.."; fail=0
note() { echo "$1: $2"; [ "$2" = ok ] || fail=1; }
log=$(mktemp); scripts/lbuild >"$log" 2>&1; code=$?
note "build" "$([ $code = 0 ] && echo ok || tail -5 "$log")"
note "warnings" "$(grep -q '^warning' "$log" && grep '^warning' "$log" | head -5 || echo ok)"
note "forbidden words" "$(grep -rnE '\b(sorry|admit|native_decide|axiom)\b|set_option linter|^\s*#(print|eval|check)' AnalysisToolkit --include=*.lean | grep -v '^\S*:[0-9]*:.*`' | head -5 | grep . || echo ok)"
note "axioms" "$(lake env lean --run scripts/LibraryDecls.lean --axioms | tail -3 | grep -vx '[0-9]* declarations, 0 with other axioms' || echo ok)"
python3 scripts/gen_root.py; note "root file" "$(git diff --quiet AnalysisToolkit.lean && echo ok || echo changed)"
note "index" "$(python3 scripts/gen_index.py --check | grep -v ', complete$' || echo ok)"
note "git status" "$(git status --porcelain | head -5 | grep . || echo ok)"
rm -f "$log"; exit $fail
