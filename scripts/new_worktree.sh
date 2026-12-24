#!/usr/bin/env bash
# Create a git worktree for a task, sharing the prebuilt Mathlib packages and seeding the build
# directory with a copy of the main build.
# Usage: scripts/new_worktree.sh <name> [base-ref] [branch-prefix]
#   creates ../wt-AnalysisToolkit/<name> on branch <branch-prefix>/<name> (default prefix: impl)
set -euo pipefail
root="$(git -C "$(dirname "$0")" rev-parse --path-format=absolute --git-common-dir | xargs dirname)"  # also from a worktree
name="$1"; base="$(git rev-parse --verify "${2:-HEAD}^{commit}")"; prefix="${3:-impl}"
wt="$(dirname "$root")/wt-AnalysisToolkit/$name"
mkdir -p "$(dirname "$root")/wt-AnalysisToolkit"
git -C "$root" worktree add -q -b "$prefix/$name" "$wt" "$base"
mkdir -p "$wt/.lake"
ln -s "$(readlink -f "$root/.lake/packages")" "$wt/.lake/packages"
if [ -d "$root/.lake/build" ]; then cp -r "$root/.lake/build" "$wt/.lake/build"; fi
echo "$wt"
