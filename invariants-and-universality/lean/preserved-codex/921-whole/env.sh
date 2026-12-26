set -euo pipefail
cd <ORIGINAL-PROOF-ROOT>
export PATH=<LEAN-ROOT>/bin:$PATH
export LEAN_PATH="<ORIGINAL-PROOF-ROOT>/out:<ORIGINAL-PROOF-ROOT>/lib:$(cat receipts/stock-path)"
opts=(--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
