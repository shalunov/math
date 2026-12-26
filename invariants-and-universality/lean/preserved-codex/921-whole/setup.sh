set -eu
cd <ORIGINAL-PROOF-ROOT>
export PATH=<LEAN-ROOT>/bin:$PATH
export HOME=<ORIGINAL-PROOF-ROOT>/cache-home
export XDG_CACHE_HOME="$HOME/.cache"
mkdir -p "$HOME" providers receipts/providers
cp -a <MATHLIB-ROOT> mathlib
cd mathlib
git rev-parse HEAD
test "$(git rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
test -z "$(git status --porcelain)"
lean --version
sha256sum "$(command -v lean)" "$(command -v leanchecker)"
lake env printenv LEAN_PATH > ../receipts/stock-path
missing=()
while read -r m; do test -s ".lake/build/lib/lean/${m//.//}.olean" || missing+=("$m"); done < ../receipts/mathlib.txt
if [ "${#missing[@]}" -gt 0 ]; then echo "Stock cache request ${missing[*]}"; lake env .lake/build/bin/cache get "${missing[@]}"; fi
while read -r m; do sha256sum ".lake/build/lib/lean/${m//.//}.olean"; done < ../receipts/mathlib.txt > ../receipts/stock.sha256
