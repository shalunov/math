import IUAtomicTruth
import IUInternalEq

/-!
# The two Separation instances for generic truth

The unbounded variables of the decision formulas range over the membership structure
on `M`. The condition variables range over the carrier `C`. Order is membership of
a Kuratowski pair in `O`, and equality of names is tested by the internal graph
formula. There are no filter parameters in these instances.
-/

set_option autoImplicit false

universe u

namespace IUActualGroundForcing

open ZFSet

namespace DecisionFormula

def Witness (M C O p σ τ : ZFSet.{u}) : Prop :=
  ∃ x ∈ M, ∃ r ∈ C, pair x r ∈ τ ∧ pair p r ∈ O ∧ EqFormula.Forced M C O p σ x

def Failure (M C O p σ τ : ZFSet.{u}) : Prop :=
  ∃ x ∈ M, ∃ r ∈ C, pair x r ∈ σ ∧ pair p r ∈ O ∧
    ∀ q ∈ C, pair q p ∈ O → ¬ Witness M C O q x τ

def DecideWitness (M C O p σ τ : ZFSet.{u}) : Prop :=
  Witness M C O p σ τ ∨ ∀ q ∈ C, pair q p ∈ O → ¬ Witness M C O q σ τ

def DecideEq (M C O p σ τ : ZFSet.{u}) : Prop :=
  EqFormula.Forced M C O p σ τ ∨ Failure M C O p σ τ ∨ Failure M C O p τ σ

def Member (M C O p σ τ : ZFSet.{u}) : Prop :=
  ∀ q ∈ C, pair q p ∈ O → ∃ s ∈ C, pair s q ∈ O ∧ Witness M C O s σ τ

/-- Separation over the carrier, specified on all members of the model. -/
def Separate (M C : ZFSet.{u}) (φ : ZFSet.{u} → Prop) : Prop :=
  ∃ D ∈ M, ∀ x ∈ M, x ∈ D ↔ x ∈ C ∧ φ x

end DecisionFormula

open DecisionFormula

structure DecisionFragment (M : ZFSet.{u}) : Prop extends EqFragment M where
  sepWitness : ∀ C ∈ M, ∀ O ∈ M, ∀ σ ∈ M, ∀ τ ∈ M,
    Separate M C (fun p => DecideWitness M C O p σ τ)
  sepEq : ∀ C ∈ M, ∀ O ∈ M, ∀ σ ∈ M, ∀ τ ∈ M,
    Separate M C (fun p => DecideEq M C O p σ τ)

variable {M : ZFSet.{u}} (P : InternalForcing M)

namespace DecisionFormula

variable (B : EqFragment M) (p : P.Conditions) {σ τ : ZFSet.{u}}

include B in
theorem witness_iff (hσ : σ ∈ M) (hτ : τ ∈ M) :
    Witness M P.carrier P.orderCode p.val σ τ ↔ entryWitness P p σ τ := by
  constructor
  · rintro ⟨x, hx, r, hr, hxr, hpr, he⟩
    exact ⟨x, ⟨r, hr⟩, hxr, hpr, (internalEq_iff P B p hσ hx).mp he⟩
  · rintro ⟨x, r, hxr, hpr, he⟩
    have hx := P.child_mem hτ hxr
    exact ⟨x, hx, r.val, r.property, hxr, hpr, (internalEq_iff P B p hσ hx).mpr he⟩

include B in
theorem failure_iff (hσ : σ ∈ M) (hτ : τ ∈ M) :
    Failure M P.carrier P.orderCode p.val σ τ ↔ sideFailure P p σ τ := by
  constructor
  · rintro ⟨x, hx, r, hr, hxr, hpr, hn⟩
    exact ⟨x, ⟨r, hr⟩, hxr, hpr, fun q hq he =>
      hn q.val q.property hq ((witness_iff P B q hx hτ).mpr he)⟩
  · rintro ⟨x, r, hxr, hpr, hn⟩
    have hx := P.child_mem hσ hxr
    exact ⟨x, hx, r.val, r.property, hxr, hpr, fun q hq hqp he =>
      hn ⟨q, hq⟩ hqp ((witness_iff P B ⟨q, hq⟩ hx hτ).mp he)⟩

include B in
theorem decideWitness_iff (hσ : σ ∈ M) (hτ : τ ∈ M) :
    DecideWitness M P.carrier P.orderCode p.val σ τ ↔ witnessDecision P σ τ p := by
  refine or_congr (witness_iff P B p hσ hτ) ?_
  exact ⟨fun h q hq he => h q.val q.property hq ((witness_iff P B q hσ hτ).mpr he),
    fun h q hq hqp he => h ⟨q, hq⟩ hqp ((witness_iff P B ⟨q, hq⟩ hσ hτ).mp he)⟩

include B in
theorem decideEq_iff (hσ : σ ∈ M) (hτ : τ ∈ M) :
    DecideEq M P.carrier P.orderCode p.val σ τ ↔ eqDecision P σ τ p :=
  or_congr (internalEq_iff P B p hσ hτ)
    (or_congr (failure_iff P B p hσ hτ) (failure_iff P B p hτ hσ))

include B in
theorem member_iff (hσ : σ ∈ M) (hτ : τ ∈ M) :
    Member M P.carrier P.orderCode p.val σ τ ↔ AtomicForcesMem P p σ τ := by
  rw [atomicForcesMem_iff]
  constructor
  · intro h q hq
    obtain ⟨s, hs, hsq, hw⟩ := h q.val q.property hq
    obtain ⟨x, r, hxr, hsr, he⟩ := (witness_iff P B ⟨s, hs⟩ hσ hτ).mp hw
    exact ⟨⟨s, hs⟩, x, r, hsq, hxr, hsr, he⟩
  · intro h q hq hqp
    obtain ⟨s, x, r, hsq, hxr, hsr, he⟩ := h ⟨q, hq⟩ hqp
    exact ⟨s.val, s.property, hsq, (witness_iff P B s hσ hτ).mpr ⟨x, r, hxr, hsr, he⟩⟩

theorem coded {φ : ZFSet.{u} → Prop} {f : P.Conditions → Prop} (h : Separate M P.carrier φ)
    (hφ : ∀ p : P.Conditions, φ p.val ↔ f p) : CodedSet P f := by
  obtain ⟨D, hD, hd⟩ := h
  refine ⟨D, hD, ?_, ?_⟩
  · intro x hx
    exact ((hd x (P.down hD hx)).mp hx).1
  · intro p
    rw [hd _ (P.down P.carrier_mem p.property)]
    exact ⟨fun h => (hφ p).mp h.2, fun h => ⟨p.property, (hφ p).mpr h⟩⟩

end DecisionFormula

variable (B : DecisionFragment M) {G : Set P.Conditions}

include B in
theorem witnessDecision_coded ⦃σ τ : ZFSet.{u}⦄ (hσ : σ ∈ M) (hτ : τ ∈ M) :
    CodedSet P (witnessDecision P σ τ) :=
  coded P (B.sepWitness _ P.carrier_mem _ P.order_mem σ hσ τ hτ)
    (fun p => decideWitness_iff P B.toEqFragment p hσ hτ)

include B in
theorem eqDecision_coded ⦃σ τ : ZFSet.{u}⦄ (hσ : σ ∈ M) (hτ : τ ∈ M) :
    CodedSet P (eqDecision P σ τ) :=
  coded P (B.sepEq _ P.carrier_mem _ P.order_mem σ hσ τ hτ)
    (fun p => decideEq_iff P B.toEqFragment p hσ hτ)

include B in
theorem atomic_eq_iff (hG : Generic P G) {σ τ : ZFSet.{u}} (hσ : σ ∈ M) (hτ : τ ∈ M) :
    val P G σ = val P G τ ↔ ∃ p ∈ G, AtomicForcesEq P p σ τ :=
  atomic_eq_of_codes hG (witnessDecision_coded P B) (eqDecision_coded P B) hσ hτ

include B in
theorem atomic_mem_iff (hG : Generic P G) {σ τ : ZFSet.{u}} (hσ : σ ∈ M) (hτ : τ ∈ M) :
    val P G σ ∈ val P G τ ↔ ∃ p ∈ G, AtomicForcesMem P p σ τ :=
  atomic_mem_of_codes hG (witnessDecision_coded P B) (eqDecision_coded P B) hσ hτ

end IUActualGroundForcing
