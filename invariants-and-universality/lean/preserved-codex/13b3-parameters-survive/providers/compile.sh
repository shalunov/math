source env.sh
for N in IUActualGroundForcing IUValuation IUCheckGround IUInternalEq IUAtomicTruth IUDecisions IUGroundBase IUTable IUMembership IUFragment; do
  echo "$N"
  test ! -f providers/out/$N.olean
  {
    echo "shalunov/math@a85fb33337f60614bc3a2d5ea1caaa3f3f80f776:invariants-and-universality/lean/verified/components/actual-ground-forcing/$N.lean"
    lean --version
    git hash-object providers/src/$N.lean
    sha256sum providers/src/$N.lean
    lean --deps providers/src/$N.lean
    set -x
    lean -t0 -Ddebug.skipKernelTC=false -R providers/src -o providers/out/$N.olean providers/src/$N.lean
    set +x
    echo 'exit 0'
    sha256sum providers/out/$N.olean
  } >providers/$N.log 2>&1
done
