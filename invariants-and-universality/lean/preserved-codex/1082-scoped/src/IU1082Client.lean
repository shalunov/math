import IU1082
import IUCanonical
import IUEquivalence
import IUBitValues

/-!
# §10.8.2 over concrete transitive sets

The canonical stage is unique. This client uses two transitive sets, the
explicit finite model hypotheses below and the weak reduction itself.
The actual producer discharges the truth clauses. The extra preservation
premise here concerns ordinary elementary closure in generic extensions,
independently of any real, measure bound or reduction. No assertion of ZFC
model existence is needed.
-/

noncomputable section
namespace IU1082

open IUActualGroundForcing MeasureTheory ZFSet
open InvariantsUniversality.JPCube (Cantor fairHaar)
open RandomOrdinal.Formula

/-- The ground part consists of the producer's sentences, the analytic
presentation of the random algebra, syntax and arithmetic, and three
separation operations used to transfer ordinal codes. The last field
states precisely the extension part of the finite forcing fragment. -/
structure CTM (M : ZFSet.{0}) : Prop extends RandomFragment M where
  symmetry : Symmetry M
  omega_one : ∃ a, FirstUncountable M a
  coding : Counted.Coding M
  sepDecision : ∀ a ∈ M, ∀ τ ∈ M, ∀ x ∈ M, ∀ i ∈ M,
    DecisionFormula.Separate M (RandomRaw.carrier M)
      (decision M (RandomRaw.carrier M) (RandomRaw.order M) a τ x i)
  sepEntry : ∀ D ∈ M, ∀ a ∈ M, ∀ τ ∈ M,
    DecisionFormula.Separate M (prod a ZFSet.omega)
      (entry M (RandomRaw.carrier M) (RandomRaw.order M) ZFSet.omega D a τ)
  forcing : ∀ G, Generic toRandomFragment.forcing G →
    FiniteFragment (extension toRandomFragment.forcing G) ∧
    Counted.Recursion (extension toRandomFragment.forcing G)

variable {M N : ZFSet.{0}}

abbrev CTM.random (h : CTM M) : RandomStage M := h.toRandomFragment.stage

theorem CTM.fragment (h : CTM M) : Fragment h.random where
  ground := h.models
  symmetry := h.symmetry
  ordinals := {
    omega_one := h.omega_one
    coding := h.coding
    checks := h.models.eqFragment h.random.P
    labels := h.toRandomFragment.stage_labels
    sepDecision := h.sepDecision
    sepEntry := h.sepEntry
    recursion := fun hx => (h.forcing _ (h.random.generic hx)).2 }
  finite _ hx := (h.forcing _ (h.random.generic hx)).1

/-- All presentations over a fixed ground give the same actual extension. -/
theorem CTM.extension_unique (h : CTM M) (A : RandomStage M) (x : Cantor) :
    A.ext x = extension h.random.P (h.random.G x) := by
  rw [A.unique h.random]
  rfl

/-- The opening paragraph, for a named real and every actual input at
which the name is real-valued. No exceptional set is removed. -/
theorem CTM.real_name (h : CTM M) {τ} (hτ : τ ∈ M)
    (hn : HereditaryName h.random.P τ) :
    ∃ c : ℕ → Code, graph (fun n => (c n).raw) ∈ M ∧ Measurable (evaluate c) ∧
      ∀ x ∈ R M, ∀ y : Cantor,
        real y = val h.random.P (h.random.G x) τ → evaluate c x = y := by
  obtain ⟨c,hc,e⟩ := h.random.read_real (truth_of_models _ h.models) hτ hn
  exact ⟨c,hc,evaluate_measurable c,e⟩

/-- On the Borel equivalence relation, the second real is an actual
value of a total readout with a ground code. -/
theorem CTM.related_readout (h : CTM M) {x y : Cantor} (e : h.random.E x y) :
    ∃ c : ℕ → Code, graph (fun n => (c n).raw) ∈ M ∧ Measurable (evaluate c) ∧
      evaluate c x = y := by
  have hy := h.random.self_mem e.2.1
  rw [← e.2.2] at hy
  obtain ⟨c,hc,r⟩ := (h.random.realization h.models e.1).mp hy
  exact ⟨c,hc,evaluate_measurable c,r⟩

/-- The printed statement as a proposition quantified over the original
transitive sets. No forcing, decoder or readout family is a free parameter. -/
def Section1082 : Prop :=
  ∀ {M N : ZFSet.{0}} (hN : CTM N) (hM : CTM M), Printed hN.random hM.random

theorem section_10_8_2 : Section1082 :=
  fun hN hM => printed_10_8_2 hN.fragment hM.fragment

theorem source_reals (hN : CTM N) (hM : CTM M) (f : R N → R M)
    (hf : Weak hN.random hM.random f) :
    ∀ᵐ z ∂fairHaar, ∀ hz : z ∈ R N, ∀ b : Cantor, real b ∈ N →
      real b ∈ extension hM.random.P (hM.random.G (f ⟨z,hz⟩)) :=
  (section_10_8_2 hN hM).1 f hf

theorem no_weak_reduction (hN : CTM N) (hM : CTM M)
    (b : Cantor) (hb : real b ∈ N) (ho : ∀ x ∈ R M, real b ∉ hM.random.ext x) :
    ¬ ∃ f, Weak hN.random hM.random f := (section_10_8_2 hN hM).2.1 b hb ho

theorem omega_one_inequality (hN : CTM N) (hM : CTM M)
    (f : R N → R M) (hf : Weak hN.random hM.random f)
    {a b : ZFSet.{0}} (ha : FirstUncountable M a) (hb : FirstUncountable N b) :
    b ⊆ a ∧ b.rank ≤ a.rank :=
  ((section_10_8_2 hN hM).2.2 ⟨f,hf⟩).2 a b ha hb

end IU1082
