#!/usr/bin/env bash
# Built checkout of a tag in ../toolkit-releases/<tag>, which the papers link to.
# Usage: scripts/make_release.sh <tag>      (the tag must exist; an existing checkout is not touched)
set -euo pipefail
cd "$(dirname "$0")/.."
tag="${1:?usage: make_release.sh <tag>}"
git rev-parse -q --verify "refs/tags/$tag" >/dev/null || { echo "no tag $tag"; exit 1; }
dir="$(cd .. && pwd)/toolkit-releases/$tag"
[ ! -e "$dir" ] || { echo "$dir exists already"; exit 1; }
mkdir -p "$(dirname "$dir")"
git clone -q --branch "$tag" . "$dir" 2>/dev/null
# Lake compares this address with the one in the manifest of the paper, and clones again if it differs.
git -C "$dir" remote set-url origin https://github.com/joaquimortega/AnalysisToolkit
mkdir "$dir/.lake"; ln -s "$(readlink -f .lake/packages)" "$dir/.lake/packages"
cd "$dir"; scripts/lbuild | tail -1
test -z "$(git status --porcelain)" && echo "$dir: $(git rev-parse HEAD)"
