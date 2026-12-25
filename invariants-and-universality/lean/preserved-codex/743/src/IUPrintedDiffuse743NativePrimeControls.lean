import IUPrimeExtensionLiteralFixedScottTypicality492
import IUPrimeExtensionColumns
import PrintedJointOptimalLaws

/-! The native countable-structure branch of bridge.tex lines 576–580.
The single-row premise and fixed class are proved on the prime composition.
The two bounded pair inputs of the earlier single-row result are displayed
separately wherever they are still needed. -/

open Set Function Filter MeasureTheory Topology
open scoped Classical Topology
open InvariantsUniversality.Transport.JointOptimalLaws

namespace InvariantsUniversality.PrimeExtension

noncomputable section

def primeControlRelation (I J : BitIdeal ℕ) : Setoid Cantor :=
  ⟨(primeCompose I J).Rel, (primeCompose I J).rel_refl,
    (primeCompose I J).rel_symm, (primeCompose I J).rel_trans⟩

variable {I J : BitIdeal ℕ} {ι : Type*} {Y : ι → Type*}
  [∀ i, MeasurableSpace (Y i)] {H : ∀ i, Setoid (Y i)}
  (f : Observation Y H (primeControlRelation I J))
  (g : ∀ i, Y i → StructureTape) (mg : ∀ i, Measurable (g i))
  (classifies : ∀ i x y, (H i).r x y ↔ structureIso (g i x) (g i y))

include classifies in
/-- The two invariances at the input to the printed single-row argument.
Replacing an entire row works pointwise for every replacement tape. -/
theorem native_prime_single_row_inputs (hI : I.ContainsFinite) (hJ : J.ContainsFinite)
    (i : ι) :
    (∀ n x y, structureIso (g i (f.eval i x))
      (g i (f.eval i (rawRowSplice (boolCode {n}) y x)))) ∧
    (∀ x y, (∀ n, (rowTouches (bitsDiff x y) n).Finite) →
      structureIso (g i (f.eval i x)) (g i (f.eval i y))) := by
  constructor
  · intro n x y
    apply (classifies i _ _).mp
    apply f.respects
    apply primeCompose_rows_preserve (I := I) (J := J) (hI {n} (finite_singleton n))
    intro k hk
    simp only [rawRowSplice, boolCode, decide_eq_true_eq, ite_eq_right hk]
  · intro x y h
    exact (classifies i _ _).mp (f.respects i _ _ (primeCompose_finite_per_row_preserves hJ h))

/-- One original class per observation, evaluated back on the prime tape. -/
def nativeControlIntersection (z : ι → Cantor) : Set Cantor :=
  {x | ∀ i, (H i).r (f.eval i x) (f.eval i (z i))}

theorem nativeControlIntersection_invariant (z : ι → Cantor) {x y : Cantor}
    (h : (primeCompose I J).Rel x y) :
    x ∈ nativeControlIntersection f z ↔ y ∈ nativeControlIntersection f z :=
  ⟨fun hx i => (H i).trans ((H i).symm (f.respects i _ _ h)) (hx i),
    fun hy i => (H i).trans (f.respects i _ _ h) (hy i)⟩

variable [Countable ι]

include classifies mg in
theorem nativeControlIntersection_borel (z : ι → Cantor) :
    MeasurableSet (nativeControlIntersection f z) := by
  have eq : nativeControlIntersection f z =
      ⋂ i, f.eval i ⁻¹' {y | (H i).r y (f.eval i (z i))} := by
    ext x
    simp only [nativeControlIntersection, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [eq]
  exact MeasurableSet.iInter fun i =>
    (structureClass_borel_from_native_classification (mg i) (classifies i)
      (f.eval i (z i))).preimage (f.b i)

include classifies mg in
theorem nativeControlIntersection_Haar_of_bounded_pairs
    (hRank : ∀ i a, StructureRankZeroPair (g i ∘ f.eval i) a ∈ ae fairPair) :
    ∃ z : ι → Cantor, MeasurableSet (nativeControlIntersection f z) ∧
      nativeControlIntersection f z ∈ ae JPCube.fairHaar ∧
      ∃ e : Cantor → Cantor, Continuous e ∧ Injective e ∧
        range e ⊆ nativeControlIntersection f z ∧
        (∀ x y, changedColumns (e x) (e y) = changedColumns x y) ∧
        (∀ x y, (primeCompose I J).Rel (e x) (e y) ↔ (primeCompose I J).Rel x y) := by
  choose z _ hz using fun i => structureClass_Haar_of_all_bounded_pair_agreements
    ((mg i).comp (f.b i)) (hRank i)
  have m := nativeControlIntersection_borel f g mg classifies z
  have h : nativeControlIntersection f z ∈ ae JPCube.fairHaar := by
    apply eventually_countable_forall.mpr
    intro i
    exact mem_of_superset (hz i) fun _ hx => (H i).symm ((classifies i _ _).mpr hx)
  refine ⟨z,m,h,primeCompose_has_actual_column_copy I J m (.inr ?_)⟩
  rw [measure_congr (show nativeControlIntersection f z =ᵐ[JPCube.fairHaar] univ from
    (show ∀ᵐ x ∂JPCube.fairHaar, x ∈ nativeControlIntersection f z from h).mono fun _ hx => propext (iff_of_true hx trivial)), measure_univ]
  exact zero_lt_one

include classifies mg in
theorem nativeControlIntersection_category_of_bounded_pairs
    (hRank : ∀ i a, StructureRankZeroPair (g i ∘ f.eval i) a ∈ residual CantorPair) :
    ∃ z : ι → Cantor, MeasurableSet (nativeControlIntersection f z) ∧
      nativeControlIntersection f z ∈ residual Cantor := by
  choose z _ hz using fun i => structureClass_category_of_all_bounded_pair_agreements
    ((mg i).comp (f.b i)) (hRank i)
  refine ⟨z,nativeControlIntersection_borel f g mg classifies z,?_⟩
  apply eventually_countable_forall.mpr
  intro i
  exact mem_of_superset (hz i) fun _ hx => (H i).symm ((classifies i _ _).mpr hx)

end

#print axioms native_prime_single_row_inputs
#print axioms nativeControlIntersection_invariant
#print axioms nativeControlIntersection_borel
#print axioms nativeControlIntersection_Haar_of_bounded_pairs
#print axioms nativeControlIntersection_category_of_bounded_pairs

end InvariantsUniversality.PrimeExtension
