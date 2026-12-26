# Inverse fibers §8.6.3 — partial arbitrary-model proof

This delta contains no declaration named `IU863.printed_inverse_fibers_8_6_3`.
The requested proposition is `∀ M : IU823FO.Model.{u}, IU863.Printed M`.
The highest checked reduction is `IU863.counterexample_reduction` in
`src/IU863Reduction.lean`. It states that failure of the printed proposition
implies internal AD and a degree-valued internal map with the prescribed
pushforward displaying a moving-section obstruction or a finite obstruction.
It does not eliminate either obstruction. It does not assert existence or
consistency of a model.

## Sources

* shalunov/math c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32
* invariants-and-universality/Source/InvariantChoice.tex L886–904,
  blob 2cc034353cd9a50c6549fd7924becdadce71f143, also at
  6fcbf322f7427c66d562949b1380a8b2cf5c36c9
* invariants-and-universality/lean/preserved-codex/823/source-order.tsv
  blob 9270c081e2de74ccde3efc75c7830d348cc6d91c, preserved verbatim here.
  `deps.tsv` is the import closure through IU823Interpret (21 modules).
  The public bodies are referenced by path and both checksums. No copy
  of the previous §8.6.3 proof or its objects is needed or included.
* Stock Lean 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
  No Mathlib or private dependency is used.

## Checked work

* IU863Sem has the literal supplied definition. IU863Graphs proves exact
  correspondence with model graphs on the actual quotient and with
  surjections from a model-natural ordinal, including the empty set.
* IU863Dyadic replaces the two Inside witnesses with actual graph sets,
  identifies cylinders on model bit tapes, verifies the arithmetic of
  the common-refinement costs and the geometric budget at all model
  prefix lengths. IU863Tests proves definability of the AE operator.
  The fair law throughout is exactly the supplied dyadic cover predicate.
* IU863Programs proves numeric coding and uniqueness of the public finite
  machine executions. It internally enumerates a lower cone, and covers
  each enumerated tape by a cylinder of length k+i+1. This proves
  `lower_cone_null` and `singleton_null` without assuming determinacy.
* IU863Pairs constructs the off-graph test and the restricted range in
  the model by separation. The off-graph test has full ordered product
  law, and the literal pair hits the restricted range on its source cone.
  The pair calculation and conversion to a uniform output cone have
  explicit, local stability premises. They do not establish stability.
* IU863Games constructs the internal section payoff and uses AD and
  oracle simulations for both players. Each section has a base. A
  uniformly readable winning strategy almost everywhere would suffice.
* IU863Selection constructs the trimmed field without a representative
  selector, proves its pointwise finiteness and singleton-null entry law,
  and proves `selector_excludes_core` for every fixed c at the actual b.
  No inference from the join of all entries is used.
* IU863Interpret proves the equivalence of the printed proposition with
  the model interpretation of a pure membership formula with parameters.
  IU863Reduction combines all verified steps into the stated reduction.

## Open proof obligations

The first unproved head, in the notation of these sources with
`open IU823FO IU863`, is

```lean
∀ (M : Model.{u}), AD M → ∀ f : Real M → M.obj,
  DMap f → DegreeValued f → Push f →
  ∀ R : M.obj, OffGraph f R → Stable M R
```

The same uniformity is still needed with `Restricted f b R` at each b.
`Stable M R` means `∃ c, AE (EvalAt M R c)`, with the same c working
above join c r for every y in the section. The checked pointwise
quantifiers are `∀ r, ∃ c, EvalAt M R c r`. They do not commute.
In particular the off-graph calculation does not yet prove the cone of
noncomputation. A real proof of internal diagonal evaluation with this
same AE predicate would supply both instances.

The second gap is ruling out `FiniteObstruction f` under internal AD,
DMap, DegreeValued and Push. The finite unordered slice conclusion
`∃ K, AE (CoreAt M K g)` for the fields in that obstruction suffices.
Here K is an actual set of the model, g a finite internal degree field,
and the retained-degree condition quantifies over every selected member.
No ambient AD axiom, external countability of model naturals, or
unproved theorem declaration was introduced.

## Verification

Run `sha256sum -c SHA256SUMS` in the unmodified unpacked directory.
The original source hashes, object hashes, commands and statuses are
under logs. For independent checking, use a fresh unpacking and put
the specified stock Lean binaries on PATH. With a local clone of
shalunov/math containing the pinned commit, run
`bash verify.sh /absolute/path/to/math`. The script reads dependency
sources from that immutable commit, prepares missing dependencies in
the unpacking, then checks the ten new modules in modules.txt order
with trust zero, both implicit modes disabled and warnings as errors.
The separate verbose stock leanchecker calls name only those ten
modules. Audit.lean checks types, axiom sets, ownership and absence
of the unproved endpoint. It does not contain a claimed proof.
