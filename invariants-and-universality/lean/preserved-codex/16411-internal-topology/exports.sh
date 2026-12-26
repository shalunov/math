#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=${1:?absolute output path}
[[ "$out" = /* ]]
export LEAN_PATH="$out/obj:${LEAN_PATH:?supply the pinned dependencies}"
{
  lean --version
  (cd "$out" && sha256sum obj/*.olean)
  for job in topology model whole; do
    case "$job" in
      topology) m=InternalTopology16411; names=(IU16411.internal_topology IU16411.Top.pseudometric_refinement);;
      model) m=Transfer16411; names=(IU16411.model_transfer);;
      whole) m=Corollary16411; names=(IU16411.beyond_metrizable_hosts_16411);;
    esac
    echo "leanexport $m -- ${names[*]} > $job.ndjson"
    leanexport "$m" -- "${names[@]}" > "$out/$job.ndjson"
    (cd "$out" && sha256sum "$job.ndjson" && wc -lc "$job.ndjson")
    python3 export-check.py "$out/$job.ndjson" "$job"
    if [[ $job == whole ]]; then
      echo "Joined closure inspected only. The checked product receiver is reused."
      continue
    fi
    for kernel in leanchecker leanchecker-paranoid; do
      echo "$kernel --from-export $job.ndjson"
      "$kernel" --from-export "$out/$job.ndjson"
      echo "PASS $kernel ${names[*]}"
    done
    echo "python3 independent.py $job.ndjson"
    python3 independent.py "$out/$job.ndjson"
    echo "PASS nanoda_bin ${names[*]}"
  done
} 2>&1 | tee "$out/receipts/exports.log"
