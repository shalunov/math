#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export UPREF=c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32
export LEAN_NUM_THREADS=2
test "$(git hash-object order.tsv)" = 9270c081e2de74ccde3efc75c7830d348cc6d91c
mkdir -p public
python3 public.py
cd public
export LEAN_PATH="$PWD"
while read -r m p b h; do
  if test "$m" = module; then continue; fi
  lean -t0 -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
done < ../order.tsv
