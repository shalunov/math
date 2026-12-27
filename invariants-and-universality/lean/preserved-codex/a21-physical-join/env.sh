source original-workspace/stock/env.sh
export ROOT=original-workspace/PhysicalJoin PROJECTED=original-workspace/Projected SEED=original-workspace/SeedIdentity FINE=original-workspace/FineAnchor ANCHOR=original-workspace/Anchor PREV=original-workspace/Replacement SPACER=original-workspace/Spacer NEST=original-workspace/Nested FINITE=original-workspace/Continuation SMOOTH=original-workspace/IUA21
export PROVIDERS="$PROJECTED/verified:$SEED/verified:$FINE/verified:$ANCHOR/verified:$PREV/verified:$SPACER/verified:$NEST/verified:$FINITE/verified:$SMOOTH/verified:${LEAN_PATH#*:}"
export LEAN_PATH="$ROOT/dev:$PROVIDERS" LEAN_NUM_THREADS=2
