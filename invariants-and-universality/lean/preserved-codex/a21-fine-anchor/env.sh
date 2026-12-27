source original-workspace/stock/env.sh
export ROOT=original-workspace/FineAnchor ANCHOR=original-workspace/Anchor PREV=original-workspace/Replacement SPACER=original-workspace/Spacer NEST=original-workspace/Nested FINITE=original-workspace/Continuation SMOOTH=original-workspace/IUA21
export PROVIDERS="$ANCHOR/verified:$PREV/verified:$SPACER/verified:$NEST/verified:$FINITE/verified:$SMOOTH/verified:${LEAN_PATH#*:}"
export LEAN_PATH="$ROOT/dev:$PROVIDERS" LEAN_NUM_THREADS=2
