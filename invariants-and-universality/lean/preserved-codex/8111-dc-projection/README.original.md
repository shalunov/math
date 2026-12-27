# §8.11.1 — internal projection, Borel codes and strategy transfer

**Checked partial result. The ZF+DC lower inequality remains open.** The new work removes the internal countable-section projection and counterplay absoluteness gaps. The existence of a winning strategy remains to be proved. No whole-theorem credit is claimed.

## Scope and sources

The only target is the ZF+DC clause of [Cone content, inv:t:content](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/InvariantChoice.tex#L1680-L1744), blob 2cc034353cd9a50c6549fd7924becdadce71f143. The printed assertion at lines 1692–1699 asks for equality of the admissible content and the infimum of outer measures above bases on a cone, for Borel incidence with countable sections. This continuation leaves the checked AD arm and DC upper bound intact. It makes no claim for a different numbered result.

The [frozen source package](https://github.com/shalunov/math/tree/4a3920449e2f988044fcf66924b2bfef306c85f7/invariants-and-universality/lean/preserved-codex/8111-cone-content/) is pinned to shalunov/math 4a3920449e2f988044fcf66924b2bfef306c85f7. Its original source-order.tsv has Git blob 303506a762d089ddd8ce4cf1888f747e4a2c9ab1. The [coverage entry](https://github.com/shalunov/math/blob/f56ffb3941729be1104874fe7130fd6365908528/invariants-and-universality/lean/Recent-coverage.md) at the last inspection records the AD result, DC upper bound and Borel witness.

## Main checked theorem

Import D8111Boards. The endpoint IU8111DC.projection_scope_8_11_1 uses only the given IU823FO.Model, its internal DC, the family F, BorelIncidence and Sections. It proves Borelness of the literal Escape predicate, a real coding all dyadic payoff names with internal evaluation graphs, and Borelness and unique coded evaluation for each actual board and its coded counterplays. logs/D8111Audit.log contains the elaborated types. The original chart, membership structure, oracle, game and payoffs are unchanged.

### Extraction and recursion

D8111Words through D8111Extraction prove plays_codes and triple_codes. The basis is the actual finite prefix of both numerical plays, with the extra real on the triple chart. The codes label internal finite words with cylinders, unary complements and countable unions. Induction ranges over sets in the same model. The simultaneous lower and upper recursion is obtained by quantifying over internal bounds and then using internal well-founded induction to prove equality. Separation forms its columns and Replacement collects the unique value graph. The code events form an actual internal sigma family. DC selects a sequence of real codes and Replacement collects their unique evaluations. In the reverse direction, induction places the columns in every internal sigma family. Both directions test the very same chart addresses.

### Countable-section projection

D8111Stamp through D8111Uniform prove countable_projection for any Borel relation on the actual triple chart with internally countable sections. In particular escape_borel is applied to the frozen witnesses_borel and witnesses_countable. The closed parameters carry a real and the unique certificate for each truth value, with least successful alternatives at union nodes. The parameter-to-real map is injective on each fiber. The finite feasible tree has exactly these parameters as branches.

The proof uses the two-incomparable-extensions derivative and isolated domains of [Ruiyuan Chen, On Lusin–Novikov uniformization, §§1–2](https://rynchn.github.io/math/lusin-novikov.pdf#page=2), PDF SHA-256 9adae760749e3174099a13456b63a88710a68f5255b0393265d269d9b60730bb. For boundedness it constructs a common real-coded strict partial order directly from the tree of finite simultaneous splitting tests. This is a variation on Chen's comparison by linear orders. A queue forces every pending prefix to split eventually while one play prefix grows. An internal infinite run would yield a single play and a splitting family of feasible prefixes. The section injection then gives an internal diagonal branch missing its own index. Internal induction on this well-founded order proves Borelness of the derivative stages and uniform extinction. Each stage intersects the feasible tree with the derivative outputs at all strict predecessors, as checked by common_rank. The isolated-branch domains form a single internal sequence, and their union is precisely the projection. board_borel from IU8111Scope turns this into Borelness of every literal WinSet.

### Counterplay emptiness and transfer

D8111Counter through D8111InnerBoard prove the following steps.

1. For each given internal strategy and either role, its counterplay set has a real code with unique evaluation. An arithmetic finite-prefix search tree is internally well-founded exactly when a given coded set is empty.
2. The internal order admits a membership ranking by well-founded recursion, separation and Replacement. Foundation suffices for the converse. No external induction on a nonstandard omega is used.
3. Inclusion requires only a transitive membership embedding preserving omega. Transfer of numerical recursion follows from its actual trace objects. Inclusion.absolute_search transfers absence of an accepting path. Inclusion.absolute_empty transfers emptiness for the same well-founded code. An explicit code for failure to follow a strategy ensures that the counterplay codes agree in both structures even on new outer plays.
4. Inclusion.inner_game constructs the inner payoff from a shared real code and proves that either player's inner winning strategy lifts. D8111Boards assembles all dyadic board codes in the original model.

## Precisely what is missing

For each board W with these codes, a proof of Wins M W True or Wins M W False is still needed. The transfer lemma is relative to a transitive common-omega inclusion containing the payoff code. This package does not construct L[p] for an arbitrary M and does not prove Borel determinacy inside L[p]. Alternatively an in-model proof of Borel determinacy on these plays would suffice. The ordinary public Lean theorem on external games cannot supply this object. Once the strategy exists, the frozen board_decided, cone_content_dc_of_decided and common_value give the original lower argument and the common internal cut. No assumption of determinacy or of an inner model appears in the new scoped endpoint.

## Verification and file layout

Lean 4.35.0 for x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc. The project pins Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The actual closure uses the listed project modules plus the Lean distribution. frozen/ includes the toolchain and project manifests and the original public receipt. The executable hashes in frozen/821-toolchain.txt match the local Lean and leanchecker binaries.

- src/ and build/ hold the 37 new sources and objects, including the audit module. order.txt is their topological order. Their only direct frozen entry is IU8111Scope. All 65 reachable frozen providers are pinned by public paths and Git blobs in source-order.tsv. Frozen paths are relative to the repository root. All provider source and object hashes matched the frozen receipt before use. The old modules were neither changed nor replayed.
- logs/ contains the raw strict and separate named kernel outputs. Empty strict files are successful silent compilations. check uses Lean with trust zero, warnings as errors and both implicit-variable options disabled. verify runs leanchecker by module name and checks the replay line. In source-order.tsv blank replay or strict status fields are reserved for the frozen providers.
- The separate audit includes 435 explicitly named declarations including 316 theorems. Of these, 410 use propext, Classical.choice and Quot.sound, eight use propext alone and 17 use no axioms. declarations.tsv and axioms.tsv list the names and outcomes. The signatures and raw axiom reports are in logs/D8111Audit.log.
- SHA256SUMS covers every other file. For reuse, place this package's build directory and the unchanged frozen object directory on LEAN_PATH. To check only the new modules independently in a separate directory with the matching Lean binaries and a supplied absolute FROZEN_BUILD, use the following commands.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
workdir=$(mktemp -d)
cp -r src check verify order.txt "$workdir/"
cd "$workdir"
mkdir build logs
export LEAN_PATH="$PWD/build:$FROZEN_BUILD"
while read -r m; do bash check "$m"; done < order.txt
while read -r m; do bash verify "$m"; done < order.txt
```

