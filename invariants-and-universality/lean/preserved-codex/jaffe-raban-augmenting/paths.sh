# Source from the project root with existing compiled Mathlib.
: "${MATHLIB:=/workspace/deps/mathlib}"
: "${LEAN_ROOT:=/workspace/deps/lean-4.35.0-linux}"
export PATH="$LEAN_ROOT/bin:$PATH"
export LEAN_PATH="$PWD/build:$MATHLIB/.lake/build/lib/lean"
for pkg in "$MATHLIB"/.lake/packages/*; do
    if [ -d "$pkg/.lake/build/lib/lean" ]; then
        export LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
    fi
done
