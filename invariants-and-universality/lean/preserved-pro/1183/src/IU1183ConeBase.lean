module
public import IU1183Cone
import IU1183SqueezeRay
@[expose] public section
open Set Function Filter Topology Metric
open scoped Classical
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open Squeeze
universe u
set_option maxHeartbeats 1400000

def coneVertex (E : Type u) [NormedAddCommGroup E] : MetricCone E :=
  ⟨(0,0),⟨le_rfl,zero_le_one⟩,Or.inr rfl⟩

/-- The open part below the upper slice is an open ball. The chart
identifies distance from the vertex with norm, including at the vertex. -/
theorem cone_base {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (σ : H ≃ₜ sphere (0:H) 1) :
    ∃ L : {q : MetricCone H // q.val.1 < 1} ≃ₜ Metric.ball (0:H) 1,
      ∀ q, ‖(L q).val‖ = q.val.val.1 := by
  let D := {q : MetricCone H // q.val.1 < 1}
  let B := ball (0:H) 1
  let o : D := ⟨coneVertex H,zero_lt_one⟩
  let z : B := ⟨0,mem_ball_self zero_lt_one⟩
  let e : B ≃ₜ sphere (0:H) 1 := Homeomorph.unitBall.symm.trans σ
  let t (p : D) := p.val.val.1
  have ht (p : D) : 0 ≤ t p := p.val.2.1.1
  have tp (p : D) (h : p ≠ o) : 0 < t p := by
    refine (ht p).lt_of_ne (fun he => h ?_)
    exact Subtype.ext (Subtype.ext (dist_eq_zero.mp ((Cone.vertex_dist p.val).trans he.symm)))
  have cp : Continuous fun p : D => p.val.val :=
    continuous_subtype_val.comp continuous_subtype_val
  have ct : Continuous t := cp.fst
  let A (p : D) : B := ⟨ray p.val,mem_ball_zero_iff.mpr (ray_lt _)⟩
  let F (p : D) := t p • (e (A p)).val
  have hF (p : D) : ‖F p‖ = t p := by
    have h : ‖(e (A p)).val‖ = 1 := by
      simpa only [dist_zero_right] using mem_sphere.mp (e (A p)).property
    unfold F
    rw [norm_smul_of_nonneg (ht p),h,mul_one]
  have hFo : F o = 0 := norm_eq_zero.mp (hF o)
  let f (p : D) : B := ⟨F p,mem_ball_zero_iff.mpr ((hF p).trans_lt p.2)⟩
  have cf : Continuous f := by
    refine Continuous.subtype_mk (f := F) ?_ _
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : p = o
    · subst p
      change Tendsto F (𝓝 o) (𝓝 (F o))
      rw [hFo,tendsto_zero_iff_norm_tendsto_zero]
      simp only [hF]
      exact ct.tendsto o
    have ca : ContinuousAt A p := IsInducing.subtypeVal.continuousAt_iff.mpr
      ((ct.continuousAt.inv₀ (tp p hp).ne').smul cp.snd.continuousAt)
    exact ct.continuousAt.smul ((continuous_subtype_val.comp e.continuous).continuousAt.comp ca)
  let s (k : B) := ‖k.val‖
  have cs : Continuous s := continuous_subtype_val.norm
  have sp (k : B) (hk : k ≠ z) : 0 < s k :=
    norm_pos_iff.mpr (fun he => hk (Subtype.ext he))
  have sb (k : B) : s k < 1 := mem_ball_zero_iff.mp k.property
  have sz : s z = 0 := norm_zero
  let U (k : B) : sphere (0:H) 1 :=
    if h : k = z then e z else
      ⟨(s k)⁻¹ • k.val,mem_sphere.mpr (by
        rw [dist_zero_right,norm_smul_of_nonneg (inv_nonneg.mpr (sp k h).le)]
        exact inv_mul_cancel₀ (sp k h).ne')⟩
  have hU (k : B) (hk : k ≠ z) : (U k).val = (s k)⁻¹ • k.val := by
    unfold U
    rw [dite_eq_right hk]
  let v (k : B) := e.symm (U k)
  let G (k : B) : MetricCone H := ⟨(s k,s k • (v k).val),⟨norm_nonneg _,(sb k).le⟩,by
    by_cases hk : k = z
    · subst k
      exact Or.inr (show s z • (v z).val = 0 by rw [sz,zero_smul])
    refine Or.inl (show ‖s k • (v k).val‖ < s k from ?_)
    rw [norm_smul_of_nonneg (sp k hk).le]
    exact mul_lt_of_lt_one_right (sp k hk) (sb (v k))⟩
  let g (k : B) : D := ⟨G k,sb k⟩
  have gz : g z = o := Subtype.ext (Subtype.ext (Prod.ext sz (by
    change s z • (v z).val = 0
    rw [sz,zero_smul])))
  have cg : Continuous g := by
    refine Continuous.subtype_mk (f := G) ?_ _
    apply continuous_iff_continuousAt.mpr
    intro k
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    by_cases hk : k = z
    · subst k
      change Tendsto (fun x => (G x).val) (𝓝 z) (𝓝 (g z).val.val)
      rw [gz,show o.val.val = (0,0) from rfl,tendsto_iff_dist_tendsto_zero]
      simp only [Cone.vertex_dist]
      have h := cs.tendsto z
      rw [sz] at h
      exact h
    have cU : ContinuousAt U k := by
      apply IsInducing.subtypeVal.continuousAt_iff.mpr
      exact ((cs.continuousAt.inv₀ (sp k hk).ne').smul continuous_subtype_val.continuousAt).congr_of_eventuallyEq
        ((eventually_ne_nhds hk).mono (fun x hx => hU x hx))
    have cv : ContinuousAt v k := e.symm.continuous.continuousAt.comp cU
    exact cs.continuousAt.prodMk (cs.continuousAt.smul (continuous_subtype_val.continuousAt.comp cv))
  have gf : LeftInverse g f := by
    intro p
    by_cases hp : p = o
    · rw [hp,show f o = z from Subtype.ext hFo,gz]
    have ne : f p ≠ z := fun h => (tp p hp).ne ((sz.symm.trans (congrArg s h.symm)).trans (hF p))
    have hv : v (f p) = A p := by
      have hw : U (f p) = e (A p) := by
        apply Subtype.ext
        rw [hU _ ne,show s (f p) = t p from hF p]
        exact inv_smul_smul₀ (tp p hp).ne' _
      unfold v
      rw [hw,e.symm_apply_apply]
    refine Subtype.ext (Subtype.ext (Prod.ext (hF p) ?_))
    change s (f p) • (v (f p)).val = p.val.val.2
    rw [hv,show s (f p) = t p from hF p]
    exact ray_rec _
  have fg : RightInverse g f := by
    intro k
    by_cases hk : k = z
    · rw [hk,gz]
      exact Subtype.ext hFo
    have ha : A (g k) = v k := Subtype.ext (inv_smul_smul₀ (sp k hk).ne' _)
    apply Subtype.ext
    change s k • (e (A (g k))).val = k.val
    rw [ha]
    unfold v
    rw [e.apply_symm_apply,hU _ hk,smul_inv_smul₀ (sp k hk).ne']
  exact ⟨⟨⟨f,g,gf,fg⟩,cf,cg⟩,hF⟩

#check coneVertex
#check cone_base
#print axioms coneVertex
#print axioms cone_base
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
