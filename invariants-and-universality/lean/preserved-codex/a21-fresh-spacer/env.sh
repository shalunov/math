source original-workspace/stock/env.sh
export ROOT=original-workspace/Spacer FINITE=original-workspace/Continuation SMOOTH=original-workspace/IUA21
export PROVIDERS="$FINITE/verified:$SMOOTH/verified:${LEAN_PATH#*:}"
export LEAN_PATH="$ROOT/dev:$PROVIDERS" LEAN_NUM_THREADS=2
