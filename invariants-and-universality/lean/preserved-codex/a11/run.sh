#!/usr/bin/env bash
# Rebuild and verify with new logs. Neither source files nor previous logs are replaced.
set -euo pipefail
logs=${1:-local-check}
mkdir "$logs"
record() {
  local key=$1
  shift
  local status=0
  "$@" > "$logs/$key.log" 2>&1 || status=$?
  echo "$status" > "$logs/$key.exit"
  if ((status)); then tail -n 30 "$logs/$key.log" >&2; return "$status"; fi
  echo "$key passed"
}
record strict bash verify.sh
out=$(sed -n '1s/^OLEANS=//p' "$logs/strict.log")
cp "$out.objects" "$logs/objects.sha256"
record fresh bash kernel.sh "$out" fresh &
fresh=$!
record inventory bash kernel.sh "$out" inventory
record named bash kernel.sh "$out" named
wait "$fresh"
