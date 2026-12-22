#!/usr/bin/env bash
# Run the comparator from the root of the paper, with a memory cap, under the lock common to all
# projects of the machine and the build lock of the paper.  Log: comparator/last_run.log.
set -uo pipefail
PROJECT="${PROJECT:-$(basename "$(git rev-parse --path-format=absolute --git-common-dir | xargs dirname)")}"
exec 8>/tmp/papers-lean-comparator.lock; flock 8
exec 9>"/tmp/$PROJECT-lean-build.lock"; flock 9
systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 nice -n 19 \
  env LEAN_NUM_THREADS=2 COMPARATOR_BWRAP="$(cd "$(dirname "$0")" && pwd)/bwrap-pkgs" \
  lake comparator --config comparator/config.json > comparator/last_run.log 2>&1
code=$?; tail -4 comparator/last_run.log; echo "exit $code"; exit $code
