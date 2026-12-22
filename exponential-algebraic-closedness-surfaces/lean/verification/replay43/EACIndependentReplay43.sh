#!/usr/bin/env bash
set -euo pipefail
# Run after the complete target is built on the pinned Lean 4.35.0/Mathlib.
# Example: lake env bash EACIndependentReplay43.sh
here=$(cd "$(dirname "$0")" && pwd)
lean --version | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
export LEAN_NUM_THREADS=1
exec lean -j1 --run "$here/EACIndependentReplay43.lean" EACSurfaceExistence16 EAC.surface_exponential_algebraic_closedness
