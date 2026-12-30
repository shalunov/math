#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
mkdir -p build/{Gametheory,FirstJump/Majorants,FirstJump/Coding}
(cd "$MAJ" && sha256sum --quiet -c SHA256SUMS)
python3 narrow.py "$DROOT/mathlib" "$MAJ/vendor/Brouwer" build/narrow
sha256sum --quiet -c receipts/Narrow.sha256
build_g () {
  echo "Checking Gametheory.$1"
  lean -j2 -DwarningAsError=true -R build/narrow -o "build/Gametheory/$1.olean" "build/narrow/Gametheory/$1.lean"
}
build_m () {
  echo "Checking FirstJump.$1"
  lean -j2 -DwarningAsError=true -R "$MAJ" -o "build/FirstJump/$1.olean" "$MAJ/FirstJump/$1.lean"
}
case "${1:-all}" in
  all|brouwer)
    build_g Simplex & g1=$!
    build_g Scarf & g2=$!
    build_g PathComponents & g3=$!
    wait "$g1"; wait "$g2"; wait "$g3"
    for g in ScarfPath Brouwer Brouwer_product;do build_g "$g";done
    ;;
esac
case "${1:-all}" in
  all|majorants)
    for m in Cube Approximation Ball Trim Constraints Family Events Prefixes;do build_m "Majorants/$m";done
    build_m Majorants
    ;;
esac
case "${1:-all}" in
  all|coding)
    (
      cd "$MAJ"
      grep -F '/Coding/' evidence/CodingObjects.sha256 | sha256sum --quiet -c -
    )
    cp "$MAJ"/.coding/build/FirstJump/Coding/{Hilbert,Analytic,Schedule}.olean build/FirstJump/Coding/
    build_m Majorants/Coding
    ;;
esac
