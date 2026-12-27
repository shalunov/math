#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c --quiet frozen.sha256; sha256sum frozen.sha256
test "$(sha256sum ../Anchor/SHA256SUMS | cut -c1-64)" = b9b6832d5d4ea9a391eee6d28226fcbb3303a37d3dfe1a8e6bf6d194a1a09e1c
test "$(git hash-object --no-filters ../Anchor/src/DAAnchor.lean)" = 8433a9e1a91cfd79c68ead32698adcdcdc3a3cea
test "$(git hash-object --no-filters ../Replacement/src/BRNames.lean)" = b28fce313c09fa57b70e9cdeeb0d8d16ef48c81e
for d in Anchor Replacement Spacer Nested Continuation; do
 (cd "../$d"; for f in SHA256SUMS source.sha256 objects.sha256; do sha256sum -c --quiet "$f";done; sha256sum SHA256SUMS source.sha256 objects.sha256)
done
(cd ../IUA21; sha256sum -c --quiet source.sha256)
echo PASS
