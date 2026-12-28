#!/usr/bin/env bash
# Everything that must hold before a tag: clean build without warnings, no sorry, only the standard
# axioms, complete index, no linter suppressed, `#lint` and the source rules of Tau Ceti, nothing uncommitted.
set -uo pipefail
cd "$(dirname "$0")/.."; fail=0
note() { echo "$1: $2"; [ "$2" = ok ] || fail=1; }
log=$(mktemp); scripts/lbuild >"$log" 2>&1; code=$?
note "build" "$([ $code = 0 ] && echo ok || tail -5 "$log")"
note "warnings" "$(grep -q '^warning' "$log" && grep '^warning' "$log" | head -5 || echo ok)"
note "forbidden words" "$(grep -rnE '\b(sorry|admit|native_decide|axiom)\b|set_option linter|^\s*#(print|eval|check)' AnalysisToolkit --include=*.lean | grep -v '^\S*:[0-9]*:.*`' | head -5 | grep . || echo ok)"
note "axioms" "$(lake env lean --run scripts/LibraryDecls.lean --axioms | tail -3 | grep -vx '[0-9]* declarations, 0 with other axioms' || echo ok)"
# An ordinary file: in a `module` every docstring looks missing.
lint=$(mktemp --suffix=.lean); printf 'import AnalysisToolkit\n\n#lint in AnalysisToolkit\n' > "$lint"
note "lint" "$(scripts/lbuild --file "$lint" 2>&1 | tee "$log" | grep -q 'All linting checks passed' && echo ok || head -20 "$log")"; rm -f "$lint"
note "source rules" "$(python3 scripts/check_quality.py --list AnalysisToolkit > "$log" && echo ok || grep -v '^ok' "$log" | head -20)"
python3 scripts/gen_root.py; note "root file" "$(git diff --quiet AnalysisToolkit.lean && echo ok || echo changed)"
note "index" "$(python3 scripts/gen_index.py --check | grep -v ', complete$' || echo ok)"
note "git status" "$(git status --porcelain | head -5 | grep . || echo ok)"
rm -f "$log"; exit $fail
