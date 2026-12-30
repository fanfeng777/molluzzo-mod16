#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="${BUILD_DIR:-$PWD/.build}"
mkdir -p "$LEAN_PATH"
lean --version
for mod in Counting Definition Second Formula Ends EndCount PrefixRelation PeriodLower ShortDelay Packed Checks Criterion Records Molluzzo16 Reductions Results Conclusions Summation Audit; do
  echo "Checking $mod.lean"
  lean -DwarningAsError=true -o "$LEAN_PATH/$mod.olean" "$mod.lean"
done
lean -DwarningAsError=true --run ReplayProject.lean
echo PASS
