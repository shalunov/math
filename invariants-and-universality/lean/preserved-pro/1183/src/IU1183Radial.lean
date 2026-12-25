module
public import IU1183Cone
@[expose] public section
open Set Function Filter Topology Metric
open scoped Classical
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe u
set_option maxHeartbeats 1200000

/-- Fill the tip of the open half-space by radial coordinates. Both
directions are controlled at the tip even for unbounded angular coordinates. -/
theorem radial_half {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (e : H ≃ₜ Metric.sphere (0:H) 1) :
    ∃ L : {p : ℝ × H // 0 < p.1 ∨ p.1 = 0 ∧ p.2 = 0} ≃ₜ H,
      L ⟨(0,0),Or.inr ⟨rfl,rfl⟩⟩ = 0 ∧ ∀ p, p.val.1 ≤ ‖L p‖ := by
  let A := {p : ℝ × H // 0 < p.1 ∨ p.1 = 0 ∧ p.2 = 0}
  let o : A := ⟨(0,0),Or.inr ⟨rfl,rfl⟩⟩
  let R := fun p : A => p.val.1 + ‖p.val.2‖
  have hR : Continuous R := continuous_subtype_val.fst.add continuous_subtype_val.snd.norm
  have hRo : R o = 0 := by simp [R,o]
  have hs (p : A) : 0 ≤ p.val.1 := p.property.elim (fun h => h.le) (fun h => h.1.ge)
  have hl (p : A) : p.val.1 ≤ R p := le_add_of_nonneg_right (norm_nonneg _)
  have pos (p : A) (hp : p ≠ o) : 0 < p.val.1 :=
    p.property.elim id (fun h => (hp (Subtype.ext (Prod.ext h.1 h.2))).elim)
  have hu (y : sphere (0:H) 1) : ‖y.val‖ = 1 := by
    simpa only [dist_zero_right] using mem_sphere.mp y.property
  let F := fun p : A => R p • (e (p.val.1⁻¹ • p.val.2)).val
  have hF (p : A) : ‖F p‖ = R p := by
    unfold F
    rw [norm_smul_of_nonneg ((hs p).trans (hl p)),hu,mul_one]
  have hFo : F o = 0 := norm_eq_zero.mp ((hF o).trans hRo)
  have cF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : p = o
    · subst p
      change Tendsto F (𝓝 o) (𝓝 (F o))
      rw [hFo,tendsto_zero_iff_norm_tendsto_zero]
      simp only [hF]
      have h := hR.tendsto o
      rw [hRo] at h
      exact h
    have cs : ContinuousAt (fun p : A => p.val.1) p := continuous_subtype_val.fst.continuousAt
    have cy : ContinuousAt (fun p : A => p.val.2) p := continuous_subtype_val.snd.continuousAt
    exact hR.continuousAt.smul ((continuous_subtype_val.comp e.continuous).continuousAt.comp
      ((cs.inv₀ (pos p hp).ne').smul cy))
  let U : H → sphere (0:H) 1 := fun k =>
    if h : k = 0 then e 0 else
      ⟨‖k‖⁻¹ • k,mem_sphere.mpr (by
        rw [dist_zero_right,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)])⟩
  have hU (k : H) (hk : k ≠ 0) : (U k).val = ‖k‖⁻¹ • k := by
    unfold U
    rw [dite_eq_right hk]
  let v := fun k => e.symm (U k)
  let s := fun k : H => ‖k‖ / (1 + ‖v k‖)
  have sp (k : H) (hk : k ≠ 0) : 0 < s k :=
    div_pos (norm_pos_iff.mpr hk) (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _))
  have sz : s 0 = 0 := by simp [s]
  let G : H → A := fun k => ⟨(s k,s k • v k),by
    by_cases h : k = 0
    · subst k
      exact Or.inr ⟨sz,by change s 0 • v 0 = 0; rw [sz,zero_smul]⟩
    exact Or.inl (sp k h)⟩
  have hGo : G 0 = o := Subtype.ext (Prod.ext sz (by
    change s 0 • v 0 = (0:H)
    rw [sz,zero_smul]))
  have hRG (k : H) : R (G k) = ‖k‖ := by
    have h : 0 ≤ s k := hs (G k)
    change s k + ‖s k • v k‖ = ‖k‖
    rw [norm_smul_of_nonneg h]
    calc
      _ = s k * (1 + ‖v k‖) := by rw [mul_add,mul_one]
      _ = ‖k‖ := div_mul_cancel₀ _ (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)).ne'
  have cG : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro k
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    by_cases hk : k = 0
    · subst k
      change Tendsto (fun x => (G x).val) (𝓝 0) (𝓝 (G 0).val)
      rw [hGo,show o.val = 0 from rfl,tendsto_zero_iff_norm_tendsto_zero]
      have hn : Tendsto (fun x : H => ‖x‖) (𝓝 0) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp tendsto_id
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hn
        (fun _ => norm_nonneg _) (fun x => ?_)
      change ‖(G x).val‖ ≤ ‖x‖
      rw [← hRG x,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg (hs _)]
      exact max_le (hl _) (le_add_of_nonneg_left (hs _))
    have hn : ContinuousAt (fun x : H => ‖x‖) k := continuous_norm.continuousAt
    have cU : ContinuousAt U k := by
      apply IsInducing.subtypeVal.continuousAt_iff.mpr
      exact ((hn.inv₀ (norm_ne_zero_iff.mpr hk)).smul continuousAt_id).congr_of_eventuallyEq
        ((eventually_ne_nhds hk).mono (fun x hx => hU x hx))
    have cv : ContinuousAt v k := e.symm.continuous.continuousAt.comp cU
    have cs : ContinuousAt s k :=
      hn.div (continuousAt_const.add cv.norm) (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)).ne'
    exact cs.prodMk (cs.smul cv)
  have hGF : LeftInverse G F := by
    intro p
    by_cases hp : p = o
    · rw [hp,hFo,hGo]
    have h : 0 < p.val.1 := pos p hp
    have hr : 0 < R p := h.trans_le (hl p)
    have hf : F p ≠ 0 := norm_ne_zero_iff.mp ((hF p).trans_ne hr.ne')
    have hw : U (F p) = e (p.val.1⁻¹ • p.val.2) := by
      apply Subtype.ext
      rw [hU _ hf,hF]
      exact inv_smul_smul₀ hr.ne' _
    have hv : v (F p) = p.val.1⁻¹ • p.val.2 := by
      unfold v
      rw [hw,e.symm_apply_apply]
    have ht : s (F p) = p.val.1 := by
      unfold s
      rw [hF,hv,div_eq_iff (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)).ne',
        norm_smul_of_nonneg (inv_nonneg.mpr h.le),mul_add,mul_one,← mul_assoc,
        mul_inv_cancel₀ h.ne',one_mul]
    refine Subtype.ext (Prod.ext ht ?_)
    change s (F p) • v (F p) = p.val.2
    rw [ht,hv,smul_inv_smul₀ h.ne']
  have hFG : RightInverse G F := by
    intro k
    by_cases hk : k = 0
    · rw [hk,hGo,hFo]
    change R (G k) • (e ((s k)⁻¹ • s k • v k)).val = k
    rw [hRG,inv_smul_smul₀ (sp k hk).ne']
    unfold v
    rw [e.apply_symm_apply,hU _ hk,smul_inv_smul₀ (norm_ne_zero_iff.mpr hk)]
  exact ⟨⟨⟨F,G,hGF,hFG⟩,cF,cG⟩,hFo,fun p => (hl p).trans_eq (hF p).symm⟩

#print axioms radial_half
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

