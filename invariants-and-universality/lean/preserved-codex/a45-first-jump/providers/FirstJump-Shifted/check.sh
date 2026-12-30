#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
for name in "$@"; do
  stdbuf -oL lean -j2 -DwarningAsError=true -o "build/$name.olean" "$name.lean"
done
