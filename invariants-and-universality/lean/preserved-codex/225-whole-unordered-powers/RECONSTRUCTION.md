# Original source and verification files

See the [proof notes](README.md) and the [named kernel receipt](receipt/IU225Printed.kernel). The proof's 644 public imports were checked against their immutable donor paths and the release base. The archive retains 22 unchanged production modules from the earlier checkpoint, one new source closing both printed forms of Corollary 2.2.5, and its original checks. No binaries were published.

[ARCHIVE-DELIVERY.tsv](ARCHIVE-DELIVERY.tsv) maps the 87 original normal files to ordered public paths with their original lengths and hashes. Concatenate the listed parts in order for a large table or receipt. Where the map records a historical root, restore `@ORIGINAL_WORKSPACE_ROOT@/` to `/workspace/`, `@ORIGINAL_TMP_ROOT@/` to `/tmp/`, and `@ORIGINAL_SHARED_MEMORY_ROOT@/` to `/dev/shm/`. All Lean files are unchanged. The original archive checksum lists are at [top level](SHA256SUMS) and in the [earlier checkpoint](checkpoint/SHA256SUMS).
