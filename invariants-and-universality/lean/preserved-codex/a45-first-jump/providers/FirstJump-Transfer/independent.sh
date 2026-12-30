#!/usr/bin/env bash
# Check a closed export with an independently implemented kernel.
set -euo pipefail
cd "$(dirname "$0")"
out="${OUT:-recheck}"
if [[ -n "${A43:-}" ]]; then
  root="$(pwd)"
  source "$A43/env.sh"
  cd "$root"
fi
export LEAN_PATH="$PWD/$out/oleans:$LEAN_PATH"
export LEAN_NUM_THREADS=2
export LEAN_ABORT_ON_PANIC=1
file="$out/transfer.ndjson"
roots=(
  FirstJump.Transfer.transfer FirstJump.Transfer.transfer_programs
  FirstJump.Transfer.transfer_leftCE FirstJump.Transfer.transfer_rational
  FirstJump.Transfer.commonTest_iff
  FirstJump.Transfer.interp_program FirstJump.Transfer.interp_lipschitz
  FirstJump.Transfer.interp_limit FirstJump.Transfer.dyadic_effective
  FirstJump.Transfer.leftCE_iff_signed FirstJump.Transfer.scalar_sum
  FirstJump.Transfer.PrefixData.dyadic_mass
)
leanexport FirstJump.Transfer -- "${roots[@]}" > "$file"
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
