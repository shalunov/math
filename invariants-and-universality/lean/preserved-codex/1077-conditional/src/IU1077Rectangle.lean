import IU1077Four

set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Function MeasureTheory Measure Set Filter

variable {G D K : Type} [Group G] [Group D] [Group K]

/-- Cohomology between the two independent copies, on the subgroup. -/
def Bridge (i : D →* G) (c : Cocycle G K) (φ : Pair G → K) : Prop :=
  (∀ k, MeasurableSet {p | φ p = k}) ∧
    ∀ d, ∀ᵐ p ∂pairs G, φ (simultaneous (i d) p) =
      c.c (i d) p.1 * φ p * (c.c (i d) p.2)⁻¹

omit [Group K] in
theorem collision {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [Countable K] (f : X → K) : ¬ ∀ᵐ p ∂μ.prod μ, f p.1 ≠ f p.2 := by
  intro h
  have hh := ae_ae_of_ae_prod h
  have hz (k : K) : μ {x | f x = k} = 0 := by
    by_contra hk
    have hall : ∀ᵐ x ∂μ, ¬ f x = k := by
      filter_upwards [hh] with x hx he
      apply hk
      apply measure_mono_null _ (ae_iff.mp hx)
      exact fun y hy hh' => hh' (he.trans (Eq.symm hy))
    exact hk (by simpa only [not_not] using ae_iff.mp hall)
  have h0 := measure_iUnion_null hz
  have he : (⋃ k, {x | f x = k}) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨_,rfl⟩
  rw [he,measure_univ] at h0
  exact one_ne_zero h0

omit [Group G] in
theorem corners {p : Pair G → Prop} (h : ∀ᵐ x ∂pairs G, p x) :
    ∀ᵐ q ∂quads G, p (q.1.1,q.2.1) ∧ p (q.1.2,q.2.1) ∧ p (q.1.1,q.2.2) ∧ p (q.1.2,q.2.2) := by
  have fst : MeasurePreserving Prod.fst (pairs G) (fair G) := measurePreserving_fst
  have snd : MeasurePreserving Prod.snd (pairs G) (fair G) := measurePreserving_snd
  exact ((fst.prod fst).quasiMeasurePreserving.ae h).and
    (((snd.prod fst).quasiMeasurePreserving.ae h).and
      (((fst.prod snd).quasiMeasurePreserving.ae h).and ((snd.prod snd).quasiMeasurePreserving.ae h)))

def rectangle {G : Type} (φ : Pair G → K) : Set (Quad G) :=
  {q | φ (q.1.1,q.2.1) * (φ (q.1.2,q.2.1))⁻¹ =
       φ (q.1.1,q.2.2) * (φ (q.1.2,q.2.2))⁻¹}

theorem rectangular [Infinite D] [Countable K] (i : D →* G) (hi : Injective i)
    (c : Cocycle G K) (φ : Pair G → K) (h : Bridge i c φ) :
    ∀ᵐ q ∂quads G, q ∈ rectangle φ := by
  let : MeasurableSpace K := ⊤
  let : MeasurableSingletonClass K := ⟨fun _ => trivial⟩
  have m : Measurable φ := measurable_to_countable' h.1
  have ma : MeasurableSet (rectangle φ) := by
    unfold rectangle
    apply measurableSet_eq_fun <;> fun_prop
  have inv (d : D) : ∀ᵐ q ∂quads G, q ∈ rectangle φ ↔ simultaneous4 (i d) q ∈ rectangle φ := by
    filter_upwards [corners (h.2 d)] with q hq
    obtain ⟨a,b,e,f⟩ := hq
    change _ ↔ φ (simultaneous (i d) (q.1.1,q.2.1)) * (φ (simultaneous (i d) (q.1.2,q.2.1)))⁻¹ =
      φ (simultaneous (i d) (q.1.1,q.2.2)) * (φ (simultaneous (i d) (q.1.2,q.2.2)))⁻¹
    rw [a,b,e,f]
    simp only [rectangle,mem_ofPred_eq,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,
      mul_right_inj]
    rw [← mul_assoc,← mul_assoc,mul_left_inj]
  rcases ergodic_four i hi _ ma inv with h0|h1
  · have hne : ∀ᵐ q ∂quads G, q ∉ rectangle φ := by
      apply ae_iff.mpr
      exact measure_mono_null (fun q hq => of_not_not hq) h0
    obtain ⟨p,hp⟩ := (ae_ae_of_ae_prod hne).exists
    exact (collision (fair G) (fun z => φ (p.1,z) * (φ (p.2,z))⁻¹) hp).elim
  exact ae_iff.mpr h1

/-- A countable-valued bridge separates into a function of each sample. -/
theorem factor_bridge [Infinite D] [Countable K] (i : D →* G) (hi : Injective i)
    (c : Cocycle G K) (φ : Pair G → K) (h : Bridge i c φ) :
    ∃ t s : Shots G → K, (∀ k, MeasurableSet {x | t x = k}) ∧
      ∀ᵐ p ∂pairs G, φ p = t p.1 * s p.2 := by
  obtain ⟨⟨x,z⟩,hx⟩ := (ae_ae_of_ae_prod
    ((interchange (fair G)).quasiMeasurePreserving.ae (rectangular i hi c φ h))).exists
  refine ⟨fun y => φ (y,z),fun w => (φ (x,z))⁻¹ * φ (x,w),
    fun k => measurable_prodMk_right (h.1 k),?_⟩
  filter_upwards [hx] with p hp
  change φ (x,z) * (φ (p.1,z))⁻¹ = φ (x,p.2) * (φ p)⁻¹ at hp
  have he := congrArg Inv.inv hp
  simp only [mul_inv_rev,inv_inv] at he
  rw [← mul_assoc]
  exact (mul_inv_eq_iff_eq_mul.mp he.symm)

end
end IU1077
