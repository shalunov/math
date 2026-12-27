#!/usr/bin/env bash
# Optional clean-room build of the pinned public imports into a new directory.
set -euo pipefail
cd "$(dirname "$0")"/..
python3 checks/verify.py
out=${PRECHECKED:-$PWD/public-obj}
mkdir -p "$out"
export LEAN_PATH=$out
tail -n +2 public.tsv | while IFS=$'\t' read -r name path ignored; do
  lean -t 0 -DwarningAsError=true -R "$(dirname "$path")" -o "$out/$name.olean" "$path"
done
