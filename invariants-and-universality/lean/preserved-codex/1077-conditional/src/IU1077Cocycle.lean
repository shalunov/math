import IU1077Bernoulli

set_option autoImplicit false
open scoped Classical Pointwise
namespace IU1077
noncomputable section
open Function MeasureTheory Set Filter InvariantsUniversality.RankCut
variable {G K : Type} [Group G] [Group K] {X : Type}
    [MeasurableSpace X] [StandardBorelSpace X]

/-- An actual countable-valued cocycle on the full binary shift. -/
structure Cocycle (G K : Type) [Group G] [Group K] where
  c : G → (G → Bool) → K
  measurable : ∀ g k, MeasurableSet {x | c g x = k}
  law : ∀ g h x, c (g*h) x = c g (shift h x) * c h x

def Untwists (c : Cocycle G K) (ρ : G →* K) (t : (G → Bool) → K) : Prop :=
  (∀ k, MeasurableSet {x | t x = k}) ∧
    ∀ g, ∀ᵐ x ∂fair G, c.c g x = t (shift g x) * ρ g * (t x)⁻¹

/-- Countable fibres contradict invariance under an infinite subgroup. -/
theorem invariant_fibre (H : Subgroup G) [Infinite H] [Countable G]
    (f : (G → Bool) → X) (mf : Measurable f) (cf : ∀ y, {x | f x = y}.Countable)
    (hf : ∀ g ∈ H, ∀ᵐ x ∂fair G, f (shift g x) = f x) : False := by
  have : Infinite G := Infinite.of_injective H.subtype H.subtype_injective
  obtain ⟨A,ma,sep⟩ := exists_seq_separating X MeasurableSet.univ univ
  have fixed (n : ℕ) : ∀ᵐ x ∂fair G, f x ∈ A n ↔ fair G (f ⁻¹' A n) ≠ 0 := by
    rcases ergodic_shift H (f ⁻¹' A n) (mf (ma n)) (fun g hg => by
      filter_upwards [hf g hg] with x hx
      rw [mem_preimage,mem_preimage,hx]) with h|h
    · have ht : ∀ᵐ x ∂fair G, f x ∉ A n := ae_iff.mpr (by simp only [not_not]; exact h)
      filter_upwards [ht] with x hx
      simp [h,hx]
    · have ht : ∀ᵐ x ∂fair G, f x ∈ A n := ae_iff.mpr h
      have hp : fair G (f ⁻¹' A n) ≠ 0 := by
        rw [(show fair G (f ⁻¹' A n) = fair G univ from
          (ae_iff_measure_eq (mf (ma n)).nullMeasurableSet).mp ht),measure_univ]
        exact one_ne_zero
      filter_upwards [ht] with x hx
      exact iff_of_true hx hp
  have hall := ae_all_iff.mpr fixed
  obtain ⟨x,hx⟩ := hall.exists
  have off : ∀ᵐ y ∂fair G, f y ≠ f x := ae_iff.mpr (by
    simpa using (cf (f x)).measure_zero (fair G))
  obtain ⟨y,hy,hne⟩ := (hall.and off).exists
  exact hne (sep _ trivial _ trivial fun n => (hy n).trans (hx n).symm)

variable [MulAction K X] [MeasurableConstSMul K X]

omit [StandardBorelSpace X] [MeasurableConstSMul K X] in
theorem orbit_fibres [Countable G] {f : (G → Bool) → X}
    (hr : BorelReduction (bernoulli G) (MulAction.orbitRel K X) f) (y : X) :
    {x | f x = y}.Countable := by
  by_cases h : ∃ z, f z = y
  · obtain ⟨z,rfl⟩ := h
    apply (countable_range (fun g : G => shift g z)).mono
    intro x hx
    apply (hr.2 x z).mpr
    rw [show f x = f z from hx]
  exact countable_empty.mono (fun x hx => h ⟨x,hx⟩)

theorem extract_cocycle [IsCancelSMul K X] {f : (G → Bool) → X}
    (hr : BorelReduction (bernoulli G) (MulAction.orbitRel K X) f) :
    ∃ c : Cocycle G K, ∀ g x, c.c g x • f x = f (shift g x) := by
  have move (g : G) (x : G → Bool) : ∃ k : K, k • f x = f (shift g x) :=
    (hr.2 (shift g x) x).mp ⟨g,rfl⟩
  choose c hc using move
  refine ⟨⟨c,?_,?_⟩,hc⟩
  · intro g k
    have he : {x | c g x = k} = {x | k • f x = f (shift g x)} := by
      ext x
      constructor
      · intro h
        exact (show c g x = k from h) ▸ hc g x
      intro h
      exact IsCancelSMul.right_cancel _ _ (f x) ((hc g x).trans h.symm)
    rw [he]
    exact measurableSet_eq_fun (hr.1.const_smul k) (hr.1.comp (shift_measurable g))
  intro g h x
  apply IsCancelSMul.right_cancel _ _ (f x)
  rw [hc,mul_smul,hc,hc,shift_mul]

/-- Once a measurable transfer is obtained, its homomorphism has finite kernel.
The proof uses a.e. equations and retains the original countable-fibre map. -/
theorem kernel_finite [Countable K] [Countable G] {f : (G → Bool) → X}
    (hr : BorelReduction (bernoulli G) (MulAction.orbitRel K X) f)
    (c : Cocycle G K) (hc : ∀ g x, c.c g x • f x = f (shift g x))
    (ρ : G →* K) (t : (G → Bool) → K) (h : Untwists c ρ t) :
    Finite ρ.ker := by
  by_contra hi
  have := not_finite_iff_infinite.mp hi
  let F (x : G → Bool) := (t x)⁻¹ • f x
  have mF : Measurable F := by
    let _ : MeasurableSpace K := ⊤
    have mt : Measurable t := measurable_to_countable' h.1
    have ma : Measurable (fun p : X × K => p.2⁻¹ • p.1) :=
      measurable_from_prod_countable_left fun k => measurable_id.const_smul k⁻¹
    exact ma.comp (hr.1.prodMk mt)
  have cF (y : X) : {x | F x = y}.Countable := by
    apply (countable_iUnion (fun k : K => orbit_fibres hr (k • y))).mono
    intro x hx
    apply mem_iUnion.mpr
    exact ⟨t x, by rw [← show F x = y from hx]; exact (smul_inv_smul (t x) (f x)).symm⟩
  apply invariant_fibre ρ.ker F mF cF
  intro g hg
  filter_upwards [h.2 g] with x hx
  unfold F
  rw [← hc g x,hx,MonoidHom.mem_ker.mp hg,mul_one,mul_smul,inv_smul_smul]

end
end IU1077
