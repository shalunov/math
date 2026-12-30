#!/usr/bin/env bash
# Check a closed export with an independently implemented kernel.
set -euo pipefail
cd "$(dirname "$0")"
out="${OUT:-recheck}"
if [[ -n "${A43:-}" ]]; then
  root="$(pwd)"
  source "$A43/env.sh"
  export LEAN_PATH="$RROOT/build"
  cd "$root"
fi
export LEAN_PATH="$PWD/$out/oleans:$LEAN_PATH"
export LEAN_NUM_THREADS=2
export LEAN_ABORT_ON_PANIC=1
file="$out/transfer.ndjson"
roots=(
  FirstJump.Transfer.Internal.transfer
  FirstJump.Transfer.Internal.transfer_rational
  FirstJump.Transfer.Internal.transfer_twoTests
  FirstJump.Transfer.Internal.commonTest_iff
  FirstJump.Transfer.Internal.transfer_names
  FirstJump.Transfer.Internal.rational_name
  FirstJump.Transfer.Internal.rounded_pc
  FirstJump.Transfer.Internal.comparison
  FirstJump.Transfer.Internal.bad_budget
  FirstJump.Transfer.Internal.missed
  FirstJump.Transfer.Internal.clock_slope
  FirstJump.Transfer.Internal.endpoint
  FirstJump.Transfer.Internal.interpolate_cross
  FirstJump.Transfer.Internal.interpolate_unique
  FirstJump.Transfer.Internal.evaluate
  FirstJump.Transfer.Internal.answer_below
  FirstJump.Transfer.Internal.exact_input
  FirstJump.Transfer.Internal.parameter
  FirstJump.Transfer.Internal.tends
  FirstJump.Transfer.Internal.strict_prefix
  FirstJump.Transfer.Internal.hit
  FirstJump.Transfer.Internal.transport_pc
  FirstJump.Transfer.Internal.mass6
  FirstJump.Transfer.Internal.transport_budget
  FirstJump.Transfer.Internal.moved_mono
  FirstJump.Transfer.Internal.above_mono
  FirstJump.Transfer.Internal.common_mesh
  FirstJump.Transfer.Internal.greedy
  FirstJump.Transfer.Internal.shift_cost
  FirstJump.Transfer.Internal.trace_pc
  FirstJump.Transfer.Internal.trace_below
  FirstJump.Transfer.Internal.trace_lipschitz
  FirstJump.Transfer.Internal.trace_cauchy
  FirstJump.Transfer.Internal.trace_limit
)
leanexport FirstJump.Transfer.Internal -- "${roots[@]}" > "$file"
( cd "$out"; sha256sum transfer.ndjson ) > "$out/Export.sha256"
python3 CheckExport.py "$file" "${roots[@]}" > "$out/Export.txt"
if [[ "$out" != receipts && -r receipts/Export.txt ]]; then cmp receipts/Export.txt "$out/Export.txt"; fi
python3 - "$file" > "$out/nanoda.json" <<'PY'
import json,sys
print(json.dumps(dict(use_stdin=False,export_file_path=sys.argv[1],
    permitted_axioms=["propext","Classical.choice","Quot.sound"],
    unpermitted_axiom_hard_error=True,num_threads=2,nat_extension=True,string_extension=True)))
PY
nanoda_bin "$out/nanoda.json" > "$out/Nanoda.txt" 2>&1
echo 'nanoda exit 0' >> "$out/Nanoda.txt"
if [[ "$out" != receipts && -r receipts/Export.sha256 ]]; then cmp receipts/Export.sha256 "$out/Export.sha256"; fi
tail -8 "$out/Nanoda.txt"
