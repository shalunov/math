#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c --quiet SHA256SUMS
python3 -B checks/verify.py
python3 -B checks/receipts.py receipts
lean --version | grep -F 'version 4.35.0,' | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
if [[ ${1:-} = --verify-only ]]; then exit 0; fi
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
mkdir "$scratch/objects" "$scratch/receipts"
bash checks/public.sh "$scratch/objects"
bash checks/local.sh "$scratch/objects" "$scratch/receipts"
cat "$scratch/receipts/kernel.log"
sha256sum -c --quiet SHA256SUMS
