set -euo pipefail
source original-workspace/termwf/moving/env.sh
lean --version
sha256sum receipts/preflight.log tail-pins.tsv tail-order.tsv
while read -r m ref path blob src obj; do
  f="providers/$m.lean"
  target="objects/$m.olean"
  test ! -e "$target"
  echo "$src  $f" | sha256sum --check
  printf '$ lean %s -DmaxSynthPendingDepth=3 -R providers -o %s %s\n' "${opt[*]}" "$target" "$f"
  lean "${opt[@]}" -DmaxSynthPendingDepth=3 -R providers -o "$target" "$f"
  echo "[exit 0]"
  sha256sum "$target"
  echo "$obj  $target" | sha256sum --check || echo "different olean hash $m"
done < <(tail -n+14 tail-pins.tsv)
