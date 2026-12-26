import IU1075Join

/-! A finite set in the sample space determines one group coordinate
at a free point. Equal finite sets give exactly covariant coordinates. -/
namespace IU1075.Anchor
open MeasureTheory MulAction Set Function Filter
open scoped Classical ENNReal Topology

variable {Y Γ : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
  [Group Γ] [Countable Γ] [MulAction Γ Y] [MeasurableConstSMul Γ Y]

theorem coordinate (V : Y → Set Y) (fin : ∀ x, (V x).Finite)
    (m : ∀ a : Γ, Measurable fun x => a⁻¹ • x ∈ V x) :
    ∃ p : Y → Γ, (∀ B : Set Γ, MeasurableSet (p ⁻¹' B)) ∧
      ∀ (g : Γ) (x : Y), x ∈ V x → g • x ∈ V (g • x) →
        V x = V (g • x) → (∀ a : Γ, a • x = x → a = 1) → p (g • x) = g * p x := by
  obtain ⟨f,hf⟩ := exists_measurableEmbedding_real Y
  let A (x : Y) (a : Γ) := a⁻¹ • x ∈ V x
  let test (x : Y) (a : Γ) := A x 1 →
    A x a ∧ ∀ b : Γ, A x b → f (a⁻¹ • x) ≤ f (b⁻¹ • x)
  have mt (a : Γ) : MeasurableSet {x | test x a} := by
    apply (m 1).setOf.imp
    apply (m a).setOf.inter
    apply measurableSet_setOfPred.mpr
    apply Measurable.forall
    intro b
    apply measurableSet_setOfPred.mp
    exact (m b).setOf.imp (measurableSet_le (hf.measurable.comp (measurable_const_smul a⁻¹))
      (hf.measurable.comp (measurable_const_smul b⁻¹)))
  have ex (x : Y) : ∃ a, test x a := by
    by_cases hit : A x 1
    · let W := V x ∩ range (fun a : Γ => a⁻¹ • x)
      have hw : W.Finite := (fin x).subset inter_subset_left
      have ne : hw.toFinset.Nonempty :=
        ⟨(1 : Γ)⁻¹ • x,hw.mem_toFinset.mpr ⟨hit,1,rfl⟩⟩
      obtain ⟨y,hy,h⟩ := hw.toFinset.exists_min_image f ne
      obtain ⟨mem,a,rfl⟩ := hw.mem_toFinset.mp hy
      exact ⟨a,fun _ => ⟨mem,fun b hb => h _ (hw.mem_toFinset.mpr ⟨hb,b,rfl⟩)⟩⟩
    exact ⟨1,fun h => (hit h).elim⟩
  obtain ⟨p,mp,hp⟩ := IU1077.select_borel test mt ex
  have mb (B : Set Γ) : MeasurableSet (p ⁻¹' B) := by
    let : MeasurableSpace Γ := ⊤
    have m' : Measurable p := measurable_to_countable' mp
    exact m' (show MeasurableSet B from trivial)
  refine ⟨p,mb,?_⟩
  intro g x hx hy eq free
  obtain ⟨a,ha⟩ := hp x (by simpa [A] using hx)
  obtain ⟨b,hb⟩ := hp (g • x) (by simpa [A] using hy)
  have e (k : Γ) : (g*k)⁻¹ • (g • x) = k⁻¹ • x := by
    rw [mul_inv_rev,mul_smul,inv_smul_smul]
  have e' (l : Γ) : (g⁻¹*l)⁻¹ • x = l⁻¹ • (g • x) := by
    rw [mul_inv_rev,inv_inv,mul_smul]
  have r := ha (g⁻¹ * p (g • x)) (by unfold A; rw [e',eq]; exact b)
  have s := hb (g * p x) (by unfold A; rw [e,←eq]; exact a)
  rw [e'] at r
  rw [e] at s
  have t := hf.injective (le_antisymm s r)
  have z : (g⁻¹ * (p (g • x) * (p x)⁻¹)) • x = x := by
    rw [mul_smul,mul_smul,←t,smul_inv_smul,inv_smul_smul]
  exact mul_inv_eq_iff_eq_mul.mp (inv_mul_eq_one.mp (free _ z)).symm

omit [StandardBorelSpace Y] [Countable Γ] in
theorem bound (μ : Measure Y) [IsProbabilityMeasure μ] [SMulInvariantMeasure Γ Y μ]
    (g : Fin 3 → Γ) (A : Fin 3 → Set Γ) (disj : Pairwise fun i j => Disjoint (A i) (A j))
    (send : ∀ i x, x ∉ A i → g i * x ∈ A i)
    (p : Y → Γ) (m : ∀ B, MeasurableSet (p ⁻¹' B))
    (W : Set Y) (cov : ∀ x ∈ W, ∀ i, p (g i • x) = g i * p x) :
    3 * μ.real W ≤ 2 := by
  let D (i : Fin 3) := p ⁻¹' A i
  have le (i : Fin 3) : μ.real W ≤ 2 * μ.real (D i) := by
    have sub : W ⊆ D i ∪ (fun x : Y => g i • x) ⁻¹' D i := by
      intro x hx
      by_cases h : p x ∈ A i
      · exact Or.inl h
      exact Or.inr (show p (g i • x) ∈ A i from (cov x hx i).symm ▸ send i _ h)
    apply (measureReal_mono sub).trans
    apply (measureReal_union_le _ _).trans
    rw [(measurePreserving_smul (g i) μ).measureReal_preimage (m _).nullMeasurableSet,two_mul]
  have dp : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint D := by
    intro i _ j _ hij
    exact (disj hij).preimage p
  have mass : ∑ i, μ.real (D i) ≤ 1 := by
    rw [← measureReal_biUnion_finset dp (fun i _ => m (A i))]
    exact (measureReal_mono (subset_univ _)).trans (by simp [measureReal_def])
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i)
  rw [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  linarith

omit [StandardBorelSpace Y] in
theorem impossible (μ : Measure Y) [IsProbabilityMeasure μ]
    (W : ℕ → Set Y) (mono : Monotone W) (full : ∀ᵐ x ∂μ, ∃ n, x ∈ W n)
    (small : ∀ n, 3 * μ.real (W n) ≤ 2) : False := by
  have one : μ (⋃ n, W n) = 1 := by
    apply Eq.trans _ (measure_univ (μ := μ))
    apply measure_congr
    filter_upwards [full] with x hx
    exact propext (iff_of_true (mem_iUnion.mpr hx) (mem_univ _))
  have t := tendsto_measure_iUnion_atTop (μ := μ) mono
  rw [one] at t
  have t' := (ENNReal.tendsto_toReal (by simp : (1:ℝ≥0∞) ≠ ⊤)).comp t
  have h := le_of_tendsto (t'.const_mul 3) (Eventually.of_forall small)
  norm_num at h

end IU1075.Anchor
