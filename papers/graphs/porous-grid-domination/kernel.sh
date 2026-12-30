#!/usr/bin/env bash
# An independent proof with a full boundary band, using kernel reduction.
# Run with lake env bash kernel.sh from the repository root.
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
for name in Grid Walk Transfer Local FullBand; do
  echo "Checking $name.lean"
  lean -o "$name.olean" "$name.lean"
done
