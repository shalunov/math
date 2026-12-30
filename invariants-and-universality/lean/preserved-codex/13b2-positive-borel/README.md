# §13.B.2 — continuous graph tests: smaller consistency bound

This directory supplies the Lean formalization of the three relative-consistency implications in [Theorem §13.B.2](../../../Source/Geometry-of-Measure-Extensions.tex), label `geo:card-t:main` (the exact printed statement is in [Statement.tex](Statement.tex)).

Import `B2OwnUnpadMain`. The named endpoint is
`IU13B2.Dyadic.InternalTree.Loom.geo_card_t_main`.
The [recorded endpoint type and axiom report](receipts/B2OwnUnpadMain.audit)
give the conjunction of the three implications: Woodin plus all-set sharps,
Woodin below inaccessible ω₁-Erdős, and Woodin below Ramsey, each implying
the existence of one membership model satisfying the Cantor and real-line
graph-test conclusions, including the kernel and distinct total-map
consequences. `IU16410.Consistent` means existence of a membership model,
not an external transitive model or one with standard natural numbers.
All-set sharps use the marked-hierarchy good-indiscernibles convention;
the first implication covers arbitrary set parameters through bounded
marked codes. The ω₁-Erdős and Ramsey clauses use the stated good-set
conventions (Ramsey: Gitman–Welch, Definition 6.1 and Theorem 6.3).
A separate equivalence with partition definitions or arithmetized
completeness is not claimed. The auxiliary `silver_both_axes` also checks
the fixed canonical Silver sentence.

## Verification and inputs

Lean 4.35.0, revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`;
Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`,
with its pinned dependencies.

[SOURCE-ORDER.tsv](SOURCE-ORDER.tsv) lists the exact 5,859 non-Mathlib,
non-toolchain imports in dependency order, including the endpoint.
It includes 3,018 existing sources referenced at their original public
repository-relative paths (as present at commit
`4993a8f6184b5192c6c8167b7676b1c43c511220`), and 2,841 further
sources under this directory's `src/`. The five data columns after
module name are repository-relative path, Git blob SHA-1, source
SHA-256, original selected object SHA-256, and ordered imports excluding
Init. The object digests describe the recorded incremental build; they
are not a promise of reproducible binary bytes from another environment.
No compiled objects are required to materialize the sources.

The final 12 new modules passed strict compilation, individual
named-kernel replay and standard-axiom checks in the incremental build.
The separate [fresh kernel replay](fresh/replay.log) reconstructed
24,571 declarations reachable from the 22 named roots in an empty
kernel, comparing the root types and rejecting unsafe, partial or
nonstandard axiom declarations. Its only axioms were
`propext`, `Classical.choice` and `Quot.sound`.
These are incremental compilation and fresh proof-closure checks;
a complete cold build of all 5,859 source modules was not run for
this release. Source-only reproduction is described below.

## Reproduction

From a checkout of this release, first prepare the pinned Mathlib and
its dependencies with the matching Lean 4.35.0 toolchain. Set
`MATHLIB` to that Mathlib checkout and `REPO` to the public repository
root. In Mathlib's environment (`lake env`), use a new scratch directory:

```sh
PKG="$REPO/invariants-and-universality/lean/preserved-codex/13b2-positive-borel"
python3 "$PKG/materialize.py" "$REPO" src
mkdir obj
export LEAN_PATH="$PWD/obj:$LEAN_PATH"
```

The materializer checks each source against both recorded digests and
the dependency order, and writes only the named Lean sources into the
new flat source directory. It needs no archive or external download.
With the Mathlib object paths already configured in `LEAN_PATH`, build
the source manifest in order:

```sh
tail -n +2 "$PKG/SOURCE-ORDER.tsv" | cut -f1 |
while IFS= read -r N; do
  lean -t0 -j2 -M4300 -DautoImplicit=false -DwarningAsError=true \
    -R src -o "obj/$N.olean" "src/$N.lean" || exit 1
done
```

Then check the endpoint and replay the named proof closure:

```sh
leanchecker --verbose B2OwnUnpadMain
lean -t0 -j2 -M4300 -DautoImplicit=false -DwarningAsError=true \
  "$PKG/audit/B2OwnUnpadMain.lean"
lean -j2 -M7200 -t0 -DwarningAsError=true --run "$PKG/Replay.lean" \
  B2OwnUnpadMain "$PKG/fresh/roots" fresh.tsv
sort fresh.tsv > fresh.sorted.tsv
sort "$PKG/fresh/closure.tsv" > recorded.sorted.tsv
cmp fresh.sorted.tsv recorded.sorted.tsv
```

A warm build may reuse objects only if their toolchain, source,
import identities and recorded checked object digests agree; otherwise
rebuild the relevant modules and their affected dependents. The
fresh-kernel replay is independent of the incremental object-retention
procedure, but does not itself claim that every source was cold-compiled.
