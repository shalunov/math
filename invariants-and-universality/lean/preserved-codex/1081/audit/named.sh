#!/usr/bin/env bash
set -euo pipefail
date -u
while IFS=$'\t' read -r index kind name rest; do
  if [[ "$kind" == new ]]; then
    echo leanchecker -v "$name"
    leanchecker -v "$name"
    echo "$name exit 0"
  fi
done < receipts/modules.tsv
date -u
