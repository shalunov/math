import Mathlib.Probability.ProductMeasure

/-! Least-Supports.tex, §2.3.1, lines 574–583. A completed event
unchanged by finitely many pairs of coordinates is null or conull
for the product of the two independent input laws. -/

open Set Function Filter MeasureTheory
open scoped Classical ENNReal

namespace InvariantsUniversality.Resampling

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : (i : ℕ) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Take the first n coordinates of one input and the tail of a second. -/
private def prefixMerge (n : ℕ) (z : (∀ i, X i) × (∀ i, X i)) : ∀ i, X i :=
  fun i => if i < n then z.1 i else z.2 i

private theorem prefixMerge_preserves (n : ℕ) :
    MeasurePreserving (prefixMerge n)
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) (Measure.infinitePi μ) := by
  have hm : Measurable (prefixMerge (X := X) n) := by
    apply measurable_pi_iff.mpr
    intro i
    unfold prefixMerge
    by_cases hi : i < n
    · simp only [ite_eq_left hi]
      exact (measurable_pi_apply i).comp measurable_fst
    · simp only [ite_eq_right hi]
      exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm,Measure.eq_infinitePi μ ?_⟩
  intro s t ht
  have e : prefixMerge n ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi ((s.filter (· < n)) : Set ℕ) t ×ˢ
        Set.pi ((s.filter (fun i => ¬ i < n)) : Set ℕ) t := by
    ext z
    constructor
    · intro h
      constructor
      · intro i hi
        obtain ⟨his,hin⟩ := Finset.mem_filter.mp hi
        simpa only [prefixMerge,ite_eq_left hin] using h i his
      · intro i hi
        obtain ⟨his,hin⟩ := Finset.mem_filter.mp hi
        simpa only [prefixMerge,ite_eq_right hin] using h i his
    · rintro ⟨h₁,h₂⟩ i hi
      unfold prefixMerge
      split
      · exact h₁ i (Finset.mem_filter.mpr ⟨hi,by assumption⟩)
      · exact h₂ i (Finset.mem_filter.mpr ⟨hi,by assumption⟩)
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet (fun i _ => ht i)),e,
      Measure.prod_prod,Measure.infinitePi_pi μ (fun i _ => ht i),
      Measure.infinitePi_pi μ (fun i _ => ht i)]
  exact Finset.prod_filter_mul_prod_filter_not s (· < n) (fun i => μ i (t i))

/-- Independence of every finite cylinder. The preimage under a split
at the end of the prefix is a literal rectangle. The tail event is
allowed to be measurable only in the completion. -/
theorem finite_change_cylinder_independent {A : Set (∀ i, X i)}
    (mA : NullMeasurableSet A (Measure.infinitePi μ))
    (inv : ∀ x y : (∀ i, X i), {i | x i ≠ y i}.Finite → (x ∈ A ↔ y ∈ A))
    (s : Finset ℕ) (t : ∀ i, Set (X i)) (ht : ∀ i, MeasurableSet (t i)) :
    Measure.infinitePi μ (Set.pi (s : Set ℕ) t ∩ A) =
      Measure.infinitePi μ (Set.pi (s : Set ℕ) t) * Measure.infinitePi μ A := by
  obtain ⟨n,hn⟩ := s.exists_nat_subset_range
  let B := Set.pi (s : Set ℕ) t
  have mB : MeasurableSet B := MeasurableSet.pi s.countable_toSet (fun i _ => ht i)
  have e : prefixMerge n ⁻¹' (B ∩ A) = B ×ˢ A := by
    ext z
    have hA : prefixMerge n z ∈ A ↔ z.2 ∈ A := by
      apply inv
      apply (Set.finite_Iio n).subset
      intro i hi
      by_contra h
      exact hi (ite_eq_right h)
    have hB : prefixMerge n z ∈ B ↔ z.1 ∈ B := by
      have eq (i : ℕ) (hi : i ∈ s) : prefixMerge n z i = z.1 i :=
        ite_eq_left (Finset.mem_range.mp (hn hi))
      constructor
      · intro h i hi
        exact eq i hi ▸ h i hi
      · intro h i hi
        rw [eq i hi]
        exact h i hi
    exact and_congr hB hA
  rw [← (prefixMerge_preserves μ n).measure_preimage (mB.nullMeasurableSet.inter mA),
      e,Measure.prod_prod]

/-- The single-input zero-one step. Conditioning on an event of positive
mass leaves all finite box probabilities unchanged, hence preserves the
whole product law. -/
theorem measure_finite_change_zero_one {A : Set (∀ i, X i)}
    (mA : NullMeasurableSet A (Measure.infinitePi μ))
    (inv : ∀ x y : (∀ i, X i), {i | x i ≠ y i}.Finite → (x ∈ A ↔ y ∈ A)) :
    Measure.infinitePi μ A = 0 ∨ Measure.infinitePi μ Aᶜ = 0 := by
  let P := Measure.infinitePi μ
  let c := P A
  by_cases hc : c = 0
  · exact Or.inl hc
  have fin : c ≠ ∞ := measure_ne_top P A
  have h : c⁻¹ • P.restrict A = P := by
    apply Measure.eq_infinitePi
    intro s t ht
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply₀' mA,
      finite_change_cylinder_independent μ mA inv s t ht]
    change c⁻¹ * (_ * c) = _
    rw [mul_comm _ c,← mul_assoc,ENNReal.inv_mul_cancel hc fin,one_mul]
    exact Measure.infinitePi_pi μ (fun i _ => ht i)
  have one : P A = 1 := by
    have eq := congrArg (fun ν : Measure (∀ i, X i) => ν A) h
    change (c⁻¹ • P.restrict A) A = P A at eq
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply₀' mA,inter_self,
        ENNReal.inv_mul_cancel hc fin] at eq
    exact eq.symm
  right
  rw [measure_compl₀ mA fin,measure_univ,one,tsub_self]

/-- The probability zero-one assertion for the actual ordered pair
law. Good sections of a measurable representative supply completion
measurability, while finite-change invariance is used on the original
event itself. No uniform choice of representatives is required. -/
theorem measure_pair_zero_one
    {E : Set ((∀ i, X i) × (∀ i, X i))}
    (mE : NullMeasurableSet E ((Measure.infinitePi μ).prod (Measure.infinitePi μ)))
    (inv : ∀ p q : (∀ i, X i) × (∀ i, X i),
      {i | (p.1 i,p.2 i) ≠ (q.1 i,q.2 i)}.Finite → (p ∈ E ↔ q ∈ E)) :
    ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) E = 0 ∨
    ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) Eᶜ = 0 := by
  let P := Measure.infinitePi μ
  let Z := {x | P (Prod.mk x ⁻¹' E) = 0}
  obtain ⟨D,mD,hD⟩ := mE
  have mE : NullMeasurableSet E (P.prod P) := ⟨D,mD,hD⟩
  have sec : ∀ᵐ x ∂P, (Prod.mk x ⁻¹' E) =ᵐ[P] (Prod.mk x ⁻¹' D) :=
    Measure.ae_ae_of_ae_prod hD
  have mz : NullMeasurableSet Z P := by
    refine ⟨{x | P (Prod.mk x ⁻¹' D) = 0},
      measurableSet_eq_fun (measurable_measure_prodMk_left mD) measurable_const,?_⟩
    filter_upwards [sec] with x hx
    exact congrArg (fun a => a = 0) (measure_congr hx)
  have iz (x y : ∀ i, X i) (h : {i | x i ≠ y i}.Finite) : x ∈ Z ↔ y ∈ Z := by
    have e : Prod.mk x ⁻¹' E = Prod.mk y ⁻¹' E := by
      ext z
      apply inv (x,z) (y,z)
      simpa only [ne_eq,Prod.mk.injEq,and_true] using h
    change P (Prod.mk x ⁻¹' E) = 0 ↔ P (Prod.mk y ⁻¹' E) = 0
    rw [e]
  rcases measure_finite_change_zero_one μ mz iz with h | h
  · right
    rw [Measure.prod_apply₀ mE.compl]
    have hn : ∀ᵐ x ∂P, x ∉ Z := by simpa [ae_iff] using h
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [sec,hn] with x hx hnx
    have m : NullMeasurableSet (Prod.mk x ⁻¹' E) P :=
      ⟨Prod.mk x ⁻¹' D,measurable_prodMk_left mD,hx⟩
    have ix (y z : ∀ i, X i) (d : {i | y i ≠ z i}.Finite) :
        y ∈ Prod.mk x ⁻¹' E ↔ z ∈ Prod.mk x ⁻¹' E := by
      apply inv (x,y) (x,z)
      simpa only [ne_eq,Prod.mk.injEq,true_and] using d
    exact (measure_finite_change_zero_one μ m ix).resolve_left hnx
  · left
    rw [Measure.prod_apply₀ mE]
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    exact (show ∀ᵐ x ∂P, x ∈ Z from mem_ae_iff.mpr h)

#print axioms finite_change_cylinder_independent
#print axioms measure_finite_change_zero_one
#print axioms measure_pair_zero_one

end InvariantsUniversality.Resampling
