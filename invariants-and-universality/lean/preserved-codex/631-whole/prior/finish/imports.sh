set -euo pipefail
lean --version
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
test "$(head -1 ../packages.tsv|cut -f3)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
while IFS=$'\t' read -r m path git sha location; do
  f=$location/$m.lean
  echo "$m $git $sha"
  test "$(git hash-object "$f")" = "$git"
  test "$(sha256sum "$f"|cut -c1-64)" = "$sha"
  if [ "$location" = deps ] && ! test -e "deps/$m.olean"; then check631 "deps/$m"; fi
  test -f "$location/$m.olean"
  sha256sum "$location/$m.olean"
done <pins.tsv
echo "Providers ready, exit 0"
