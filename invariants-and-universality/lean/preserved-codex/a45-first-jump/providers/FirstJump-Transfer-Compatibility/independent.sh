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
file="$out/compatibility.ndjson"
roots=(
  FirstJump.Transfer.Internal.terminal_name
  FirstJump.Transfer.Internal.rational_name_all
  FirstJump.Transfer.Internal.name_minima
  FirstJump.Transfer.Internal.minima_iff_rational
  FirstJump.Transfer.Internal.dyadic_iff_name
  FirstJump.Transfer.Internal.leftCE_iff_rational
  FirstJump.Transfer.Internal.dyadic_to_rational
  FirstJump.Transfer.Internal.rational_to_dyadic
  FirstJump.Transfer.Internal.strictGap
  FirstJump.Transfer.Internal.upperCut
  FirstJump.Transfer.Internal.lowerCut
  FirstJump.Transfer.Internal.rounded_reaches
  FirstJump.Transfer.Internal.rounded_tolerance
  FirstJump.Transfer.Internal.change_oracle
  FirstJump.Transfer.Internal.transfer_programs
  FirstJump.Transfer.Internal.at_programs
  FirstJump.Transfer.Internal.commonTest_iff_dyadic
  FirstJump.Transfer.Internal.tested_iff
  FirstJump.Transfer.Internal.cofinal_tested_iff
  FirstJump.Transfer.Internal.transfer_dyadic
  FirstJump.Transfer.Internal.transfer_tested
  FirstJump.Transfer.Internal.tested_iff_programs
  FirstJump.Transfer.Internal.cofinal_programs
)
leanexport FirstJump.Transfer.Compatibility -- "${roots[@]}" > "$file"
( cd "$out"; sha256sum compatibility.ndjson ) > "$out/Export.sha256"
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
