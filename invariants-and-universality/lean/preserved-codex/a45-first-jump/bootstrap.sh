#!/usr/bin/env bash
# Start with a new unpacked copy of this directory.
set -euo pipefail
cd "$(dirname "$0")"
pin=770747973d3b438194ff8a0ca5c55c2ee43d281f
stock=8460a860bba650934c176d30c69b5152e1217967
path=invariants-and-universality/lean/preserved-codex/a43-relative-randomness
mkdir -p upstream evidence
git -C upstream init -q
git -C upstream fetch -q --depth 1 https://github.com/shalunov/math.git "$pin"
git -C upstream archive "$pin" "$path" | tar -C upstream --strip-components=4 -xf -
bash upstream/bootstrap-deps.sh
# Coding already uses L2Space before the original Brouwer build.
# The pinned A.4.3 cache list alone does not request all these modules.
(source upstream/env.sh; cd "$DROOT/mathlib"; lake exe cache get Mathlib)
mkdir -p deps/book
git -C deps/book init -q
git -C deps/book fetch -q --depth 1 https://github.com/shalunov/math.git "$stock"
(cd upstream; python3 prepare.py --stock --book ../deps/book)
bash build_upstream.sh
bash unpack.sh
bash build_coding.sh
bash build_scalar.sh
bash build_minima.sh
bash build_transfer.sh
bash build_majorants.sh
bash build_estimates.sh
bash build_shifted.sh
