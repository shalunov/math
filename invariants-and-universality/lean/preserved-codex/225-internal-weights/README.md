# Products of finite unordered powers · §2.2.5

**Conditional result, with numbered credit held.** All twelve new Lean modules
are in namespace `IU225`. The entry module `IU225Action` imports the whole
delta. The unconditional theorem `matching_iff_weights` proves the internal
combinatorial equivalence. `conditional_numeric` proves the printed implication
under the three precise independent model-law inputs described below.

[Printed corollary and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Least-Supports.tex#L475-L498)
in Least-Supports.tex, label `ls:cor:rweights`, Git blob
`cc5914632bfe63be2cff27afa98e0d1dbfe70de7`. See also lines 220–231,
351–379 and 447–460 of that file.

## Whole statement and conditional head

```lean
def PrintedNumeric (M : Model.{u}) : Prop :=
  AD M → ∀ A B : ListCode M, RKImage A B ↔ ∃ d v, Numeric A B d v

theorem conditional_numeric (M : Model.{u})
    (m : AD M → ∀ B : ListCode M, Marginal B)
    (e : AD M → ∀ A B : ListCode M, PrincipalExtraction A B)
    (p : AD M → ∀ A B : ListCode M, ProductTransport A B) : PrintedNumeric M
```

The first declaration names the goal. No theorem with the three arguments
removed is claimed. `iff_of_inputs` also works for a single fixed pair of
lists with just those three facts. `conditional225` uses the equivalent
active-row, destination and full-row codes. Read `IU225Numbers` and
`IU225Endpoint` for the literal formulae. In `RKImage A B`, B is the
pushforward, A the source. Every graph and every event quantifies over
objects of the arbitrary `IU823FO.Model`. No model existence claim is made.

## Printed crosswalk

| Lines | File in src, with IU225 prefix | Checked content |
|---|---|---|
| 220–231, 475–479 | Blocks, Numbers | A roster is given on a subset of internal omega with two internal length and parameter tables. Roster.present reindexes an arbitrary domain with a coded injection to omega, preserving the actual bases and lengths. Pos uses canonical cp pairs and a strict bound in N M. Positivity is required only for present rows. |
| 352–358, 485 | Blocks, Action | Perm ranges over coded total extensions restricted to positions. Within.perm and Perm.within identify exactly the families of full block permutations. group_exists gives their actual set of restricted graphs. orbit and closed prove the tagged finite orbit description and coordinate closedness among coded permutations. |
| 363–379, 485–486 | Principal, Action | Marked permits an arbitrary marked range K. The lifting permutation fixes its complement. In PrincipalOld the other permutation fixes K. A single old representative accounts for a principal image on the restricted orbit. residual_code proves that the test is internal. Marginal.no_hit uses first-order induction on a varying internal ordinal. allMarked eliminates the residual, then Marked.finish produces Match. |
| 487–493 | Extract | across uses actual transpositions. collision forces a constant row even for a collision across blocks. exclusive and dichotomy give the discrete alternative and disjointness. keep_exists keeps the least row over a common origin. extract proves local bijections and the exact counts. |
| 480–482, 494–498 | Rank, Blocks, Allocate, Numbers | Count is equinumerosity with the internal ordinal by a single model enumeration. The cardinal sum is the disjoint union of tagged ordinals. Numeric allows exactly zero, one or the whole block, requiring legality for either positive value. sortExists, sorted_same and count_unique give an intrinsic increasing enumeration. rank is defined by unique specification, independent of the given enumeration. allocate uses it simultaneously for all targets. liftPerm constructs one coded permutation per coded source permutation. Match.restriction supplies the marked graph as a set. |
| 447–460, 494–498 | Orbits, Joins, Graph | Exact graphs keep all labelled positions even for coinciding degrees. orbit_spec, Align.eq and align_of_eq identify equality of the actual internal orbit sets. finiteJoin inducts on a coded bound for each fibre. The least upper degree has the prescribed base and all inputs. descent and receiver produce one internal exact graph on the whole orbit carrier without choosing an orbit representative globally. |
| 220–231, 359–361, 475–482 | Fair, Endpoint | A single fair branch supplies independent bits at internal cp indices. row_spec verifies the bits. sample is the public degree of the public join. Full specifies null complement by countable binary cylinder covers at every precision, with common-denominator finite dyadic partial sums. event_codes supplies model sets for the tests. Match.pushes pulls each orbit event back to an ordered test before applying the independent ordered law. |

The empty roster, an empty target, singleton rows and arbitrary model-finite
ordinals are included. No ambient finiteness, family choice, existence of a
tape outside M, or ambient determinacy is required. The Lean proof uses
classical logic and the public unique-value operator. Witnesses such as
sorted enumerations are never selected by external choice over the roster.

## Missing production inputs

1. The internal fair-law producer must imply `Marginal B` on this same
   cylinder-null predicate and pairing convention. The requested facts are
   one-coordinate nonconcentration on any fixed degree and primeness for the
   union of two coded degree events. The finite union consequence is proved.
2. The compact matching producer must supply `PrincipalExtraction A B` for
   the actual source graph and all model events, including the residual
   orbit of the pointwise stabilizer of K. This input does not say K is full.
3. `ProductTransport A B` is the independent ordered finite-join law on every
   internal array event, for arbitrary disjoint nonempty coded finite fibres
   and legal parameters. It contains no quotient, equivariance or RK claim.

These are explicit proposition arguments. The previous ambient or all-reals
results do not supply them. In particular a separate IU822Internal law would
need a proved identification of its reals, fair-event tests, joins and maps
with IU823FO and these codes. No such bridge, shared support proof or general
compact classification is included. The coverage and source search at
`d30d241a40d729947e0a86dd0f84ffbc4753aebf` did not identify a compatible
producer for assembly.

## Dependencies and verification

The sole direct public import is IU823Join. The exact transitive project
closure is the first 15 modules of the
[public order](https://github.com/shalunov/math/blob/c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32/invariants-and-universality/lean/preserved-codex/823/source-order.tsv).
The same package's checked/manifest.tsv pins the objects.
`receipts/public.tsv` records all paths, blobs, source SHA-256, object
SHA-256 and imports. The original CohenModel and IU823Sem objects were used
unchanged. The next thirteen modules through IU823Join were materialized
from exact public source for definability, internal induction and arithmetic,
program semantics, actual degree and binary join. Every object SHA-256
matched. No terminal §8.2.3 module or previous §2.2.5 module was replayed.
The earlier 25,334-byte source at
`9135d7fcba9f9729db853fee378148501be3c38ce2bd06b23bb213effbfcd01d`
is separate and unchanged.

Stock Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`,
Linux x86-64. The project Mathlib pin is
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The new chain uses only
stock Lean and the identified public modules, with no Mathlib imports.

`source-order.tsv` binds all new module names, inputs, byte counts and hashes.
To check just this delta set LEAN_BIN to the pinned bin directory, SEM_CACHE
to the directory of the first two objects and PUBLIC_OBJ to that of the other
thirteen, then run `python3 verify.py` in the extracted root. Each provider
must occur only once. A fresh local directory receives the new objects and
logs. The included receipts record the strict compiler invocation, default
Lean kernel replay from imports for each named new module, and a separate
axiom audit of all 116 named theorems. The kernel tool is stock leanchecker.
The proof archive contains no dependency sources or objects.

Log-only machine paths are elided. The original build log SHA-256 is `31bcd82f03093df6fede79d9face2fdcff662cd1050b03e44bd5eb411064463e`. Both originally cached modules have exact public source identities in [the ordered list](receipts/public.tsv); any regeneration of provider objects uses the pinned source order and object hashes. Publication does not include binary caches or perform a new replay.
