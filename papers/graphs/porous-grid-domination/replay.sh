#!/usr/bin/env bash
# Run with lake env bash replay.sh from the repository root.
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
for name in Grid Walk Transfer Bounds Consequences Windows Main; do
  echo "Checking $name.lean"
  lean -o "$name.olean" "$name.lean"
done
