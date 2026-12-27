# Bounded ordinal multiplication in the relative level

The sole new source is src/IUActualRelativeOrdinalMultiplication.lean.
Its direct import is IUActualRelativeOrdinalAddition, public in shalunov/math
at 767683409ca31790251085fee435ed1f439578a3, Git blob
10bc1246e9a8442ab2b6b3175fb143a99169f56d. The exact paths, dependency
order and input and output identities appear in evidence/ordered.tsv.

## Scope

The carrier throughout is IU.CardinalFoundation.Relative.Internal.World.X
at W.level W.A W.κ.ord with the original World hypotheses.
For ordinals a and d below W.κ.ord, World.mulRows_mem puts the literal
Kuratowski graph of i ↦ (a * i).toZFSet for i < d in this carrier.
The bound uses cardinal multiplication and W.index_mem. The proof collects
pairs by functional Replacement in X after induction on the shorter cuts.

mulHistoryFormula takes [graph, a, d]. World.mulHistoryFormula_iff checks
both ordinal inputs and exact graph equality. The empty cut, zero row,
successor via the existing addFormula on [new value, previous value, a],
and limit union are covered, including zero as multiplier.
World.unique_mulHistory and World.bounded_mulHistory give the history
witnesses. mulFormula takes [value, a, b]. World.mulFormula_iff gives
the guarded product and World.unique_mul gives unique readout.
Address coding and forcing or sharp preservation remain outside this proof.

## Verification

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The retained scripts document the original warm workspace and input checks.
Only the new module was built and replayed. The strict log includes native
compilation. The named kernel run is in evidence/kernel.log. The audit
covers 46 declarations with 17 expanded proofs. See evidence/audit.lean,
evidence/audit.log, evidence/axioms.tsv and evidence/validation.log.

SHA256SUMS binds the original checkpoint, including four generated files
under out/ retained only in the worker. Public inputs stay at the listed
immutable pins. ARCHIVE-SHA256SUMS covers every other archive member.
