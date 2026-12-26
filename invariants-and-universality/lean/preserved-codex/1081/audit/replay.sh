#!/usr/bin/env bash
set -euo pipefail
# Run in the bundle directory after sourcing audit/env.sh MATHLIB WORK.
work=$1
mkdir -p "$work"
mapfile -t roots < audit/roots.txt
lean --version
date -u
printf 'leanexport IUAll1081 -- %s\n' "${roots[*]}"
leanexport IUAll1081 -- "${roots[@]}" > "$work/roots.ndjson"
echo 'export exit 0'
head -n 1 "$work/roots.ndjson"
wc -lc "$work/roots.ndjson"
sha256sum "$work/roots.ndjson"
date -u
echo 'leanchecker --from-export roots.ndjson'
leanchecker --from-export "$work/roots.ndjson"
echo 'fresh kernel exit 0'
date -u
