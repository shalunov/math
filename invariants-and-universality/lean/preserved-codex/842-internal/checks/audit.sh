#!/bin/bash
set -eu
export LEAN_PATH="$1:$2"
log="$3"
root=IURawComparisons842
strict_lean() { lean -t0 -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$@"; }
strict_lean checks/Statement.lean > "$log/statement.log"
strict_lean --run checks/Providers.lean "$root" checks/order.tsv > "$log/providers.tsv"
strict_lean --run checks/Kernel.lean "$root" $(cat checks/roots) > "$log/kernel.log"
python3 checks/verify.py "$log" > "$log/audit.log"
cat "$log/audit.log"
