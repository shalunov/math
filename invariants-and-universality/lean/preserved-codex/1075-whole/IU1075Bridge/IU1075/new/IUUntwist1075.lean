import IUSplit1075

/-! Untwist on an infinite normal subgroup, then extend by normality.
The input intertwines only the two coordinate cocycles restricted to the subgroup. -/
namespace IU1075.Untwist
open Filter MeasureTheory Set Mixing
variable {X Γ D : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [Group Γ] [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
  [Group D] [Countable D] [MeasurableSpace D] [MeasurableSingletonClass D]

def changeBy (c : Γ → X → D) (a : X → D) (g : Γ) (x : X) :=
  (a (g • x))⁻¹ * c g x * a x

theorem untwist (H : Subgroup Γ) [hn : H.Normal] [Infinite H]
    (mix : Mix μ (fun k : H => fun x : X => k.val • x))
    (c : Γ → X → D) (mc : ∀ g, Measurable (c g))
    (cc : ∀ g h x, c (g*h) x = c g (h • x) * c h x)
    (J : X × X → D) (mJ : Measurable J)
    (rel : ∀ k : H, ∀ᵐ p ∂μ.prod μ,
      J (k.val • p.1,k.val • p.2) = c k.val p.1 * J p * (c k.val p.2)⁻¹) :
    ∃ (t : X → D) (ρ : Γ →* D), Measurable t ∧
      ∀ g, ∀ᵐ x ∂μ, c g x = t (g • x) * ρ g * (t x)⁻¹ := by
  let A := fun k : H => fun x : X => k.val • x
  have ma (k : H) : MeasurePreserving (A k) μ μ := measurePreserving_smul k.val μ
  obtain ⟨a,b,ha,_,split⟩ := split_J A (fun k : H => c k.val) ma mix J mJ rel
  let d := changeBy c a
  have md (g : Γ) : Measurable (d g) := by
    exact ((ha.comp (measurable_const_smul g)).inv.mul (mc g)).mul ha
  have dc (g h : Γ) (x : X) : d (g*h) x = d g (h • x) * d h x := by
    simp [d,changeBy,cc,mul_smul,mul_assoc]
  have onH (k : H) : ∃ v, ∀ᵐ x ∂μ, d k.val x = v := by
    have e : ∀ᵐ p ∂μ.prod μ,
        d k.val p.1 = b (k.val • p.2) * c k.val p.2 * (b p.2)⁻¹ := by
      filter_upwards [rel k, split, ((ma k).prod (ma k)).quasiMeasurePreserving.ae split]
        with p h h₁ h₂
      change J (k.val • p.1,k.val • p.2) = a (k.val • p.1) * b (k.val • p.2) at h₂
      rw [h₁,h₂] at h
      calc
        d k.val p.1 = (a (k.val • p.1))⁻¹ *
            (c k.val p.1 * (a p.1 * b p.2) * (c k.val p.2)⁻¹) * c k.val p.2 * (b p.2)⁻¹ := by
          unfold d changeBy
          group
        _ = _ := by rw [← h]; group
    obtain ⟨y,hy⟩ := (Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae e)).exists
    exact ⟨b (k.val • y) * c k.val y * (b y)⁻¹,hy⟩
  have mix2 := product ma ma mix mix
  have const (g : Γ) : ∃ v, ∀ᵐ x ∂μ, d g x = v := by
    have e : ∀ᵐ p ∂μ.prod μ, d g p.1 = d g p.2 := by
      apply zero_one mix2 (measurableSet_eq_fun ((md g).comp measurable_fst)
        ((md g).comp measurable_snd)) _ (collision (d g))
      intro k
      let l : H := ⟨g * k.val * g⁻¹, hn.conj_mem k.val k.property g⟩
      obtain ⟨v,hv⟩ := onH k
      obtain ⟨w,hw⟩ := onH l
      have law : ∀ᵐ x ∂μ, d g (k.val • x) = w * d g x * v⁻¹ := by
        filter_upwards [hv,(measurePreserving_smul g μ).quasiMeasurePreserving.ae hw]
          with x hx hy
        have he := dc g k.val x
        rw [show g * k.val = l.val * g by simp [l],dc,hy,hx] at he
        exact (eq_mul_inv_iff_mul_eq.mpr he.symm)
      filter_upwards [(measurePreserving_fst (ν := μ)).quasiMeasurePreserving.ae law,
        (measurePreserving_snd (μ := μ)).quasiMeasurePreserving.ae law] with p h₁ h₂
      change (d g (k.val • p.1) = d g (k.val • p.2)) = (d g p.1 = d g p.2)
      rw [h₁,h₂]
      simp
    obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod e).exists
    exact ⟨d g x,hx.mono fun _ h => h.symm⟩
  choose v hv using const
  have mult (g h : Γ) : v (g*h) = v g * v h := by
    obtain ⟨x,e,e₁,e₂⟩ := ((hv (g*h)).and
      (((measurePreserving_smul h μ).quasiMeasurePreserving.ae (hv g)).and (hv h))).exists
    rw [← e,dc,e₁,e₂]
  let ρ : Γ →* D := ⟨⟨v, by
    have h := mult 1 1
    rw [one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)⟩,mult⟩
  refine ⟨a,ρ,ha,fun g => (hv g).mono fun x h => ?_⟩
  change c g x = a (g • x) * v g * (a x)⁻¹
  rw [← h]
  unfold d changeBy
  group

end IU1075.Untwist
