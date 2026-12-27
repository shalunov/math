set -eu
mkdir -p obj
export LEAN_PATH="$PWD/obj:$LEAN_PATH"
lean --version
lean --trust=0 -DwarningAsError=true -j2 -R src -o obj/IU11122AtomBank.olean src/IU11122AtomBank.lean
leanchecker -v IU11122AtomBank
lean --trust=0 -DwarningAsError=true --stdin < logs/axioms.stdin
lean --trust=0 -DwarningAsError=true --stdin < logs/types.stdin
