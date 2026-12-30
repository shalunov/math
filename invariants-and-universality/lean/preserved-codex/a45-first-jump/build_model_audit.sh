#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
sha256sum --quiet -c provider-sources.sha256
mkdir -p deps/FirstJump-StatementAudit
cp -a providers/FirstJump-StatementAudit/. deps/FirstJump-StatementAudit/
mkdir -p build/FirstJump build/model-providers
cd deps/FirstJump-StatementAudit
sha256sum --quiet -c SHA256SUMS
(cd "$RROOT"; sha256sum --quiet -c "$DROOT/FirstJump-StatementAudit/evidence/PublicInputs.sha256")
(cd "$DROOT/FirstJump-Minima-Internal"; sha256sum --quiet -c "$DROOT/FirstJump-StatementAudit/evidence/MinimaInputs.sha256")
LEAN_PATH="$FJROOT/build:$RROOT/build" lean -j2 -DwarningAsError=true -o "$FJROOT/build/FirstJump/StatementAudit.olean" FirstJump/StatementAudit.lean >"$FJROOT/build/model-providers/AuditInternal.txt"
lean -j2 -DwarningAsError=true -o "$FJROOT/build/FirstJump/OrdinaryStatementAudit.olean" FirstJump/OrdinaryStatementAudit.lean >"$FJROOT/build/model-providers/AuditOrdinary.txt"
cmp evidence/Internal.txt "$FJROOT/build/model-providers/AuditInternal.txt"
cmp evidence/Ordinary.txt "$FJROOT/build/model-providers/AuditOrdinary.txt"
(cd "$FJROOT/build";grep '  FirstJump/' "$DROOT/FirstJump-StatementAudit/evidence/Objects.sha256"|sha256sum --quiet -c -)
