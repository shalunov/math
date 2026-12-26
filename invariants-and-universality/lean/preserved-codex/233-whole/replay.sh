#!/bin/bash
set -eu
cd "$(dirname "$0")"
sha256sum --check --quiet SHA256SUMS
mathlib="$(realpath "$1")"
export PATH="$(cd "$mathlib" && lake env printenv PATH)"
mlpath="$(cd "$mathlib" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$PWD/build:$mlpath"
lean --version | grep -F '4.35.0'
mkdir -p build logs
python3 providers.py > logs/providers
bash validate.sh recheck
python3 verify.py recheck
