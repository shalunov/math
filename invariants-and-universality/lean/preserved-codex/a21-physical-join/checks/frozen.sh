#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c --quiet frozen.sha256; sha256sum frozen.sha256
test "$(sha256sum ../Anchor/SHA256SUMS | cut -c1-64)" = b9b6832d5d4ea9a391eee6d28226fcbb3303a37d3dfe1a8e6bf6d194a1a09e1c
test "$(git hash-object --no-filters ../Anchor/src/DAAnchor.lean)" = 8433a9e1a91cfd79c68ead32698adcdcdc3a3cea
test "$(git hash-object --no-filters ../Replacement/src/BRNames.lean)" = b28fce313c09fa57b70e9cdeeb0d8d16ef48c81e
test "$(sha256sum ../FineAnchor/SHA256SUMS | cut -c1-64)" = a9fbef6893636e4c9b6a7bb8d20e252313e2f17c06f11cdb116fbe967a95c24a
test "$(git hash-object --no-filters ../FineAnchor/src/FAAnchor.lean)" = bb5b836607951a36122f7a2d09fb6085d23fd9df
test "$(git hash-object --no-filters "$ML/Mathlib/Logic/Equiv/List.lean")" = 225de2132310bfac3c23f447f724356a619ac13c
test "$(sha256sum ../SeedIdentity/SHA256SUMS | cut -c1-64)" = e7ee5e6eed34f2ee2571f93866b3a485f469f266bd4d011b1c9e66c09fa11e46
test "$(git hash-object --no-filters ../SeedIdentity/src/SILabels.lean)" = 2ec1f9cb4be7343206cde4078a4a695496ee66ec
test "$(git hash-object --no-filters "$ML/Mathlib/Data/Nat/Pairing.lean")" = 7c13116da19d6eab136cc910cc38fc07b1205cad
test "$(sha256sum ../Projected/SHA256SUMS | cut -c1-64)" = 159452383d2bc4f8fdd888e6f0b9753db719b8b419078768e108e8c4e0cdcaf2
test "$(git hash-object --no-filters ../Projected/src/PTProjected.lean)" = 8a455fabeff87d58e35300dc8c4f30c8777bc87d
for d in Projected SeedIdentity FineAnchor Anchor Replacement Spacer Nested Continuation; do
 (cd "../$d"; for f in SHA256SUMS source.sha256 objects.sha256; do sha256sum -c --quiet "$f";done; sha256sum SHA256SUMS source.sha256 objects.sha256)
done
(cd ../IUA21; sha256sum -c --quiet source.sha256)
echo PASS
