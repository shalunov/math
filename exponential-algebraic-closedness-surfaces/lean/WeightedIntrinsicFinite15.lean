module
public import WeightedActualCutoff15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Measure MvPolynomial
open scoped ENNReal Classical Function
namespace EAC.ResultI.Weighted15
variable {n e:ℕ}

/-- The canonical trace has finite local Jacobian pair mass on every affine prime of
dimension at most e, for any polynomial banks, including non-dominant ones. -/
theorem trace_pair_finite (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (e+1))
    (π:Vec n→Vec e) (K:Set (Vec n)) (compact:IsCompact K) (p q:Fin e→MvPolynomial (Fin n) ℂ):
    (∫⁻u,frameTrace S π (mask K (fun g u=>bankJac p g u*bankJac q g u)) u)≠⊤:=by
  by_cases hh:(frameBase S π).Nonempty
  · let B:=Classical.choice (partition_frame_base S π hh)
    let α:=B.Index
    let g:=fun a:α=>B.g a.1 a.2
    let s:=fun a:α=>B.piece K a
    let μ:=fun a:α=>(volume:Measure (Vec e)).restrict (s a)
    have sp (a:α):s a⊆B.part a.1:=inter_subset_left
    have gf:=B.graphs
    have meas (p:Fin e→MvPolynomial (Fin n) ℂ) (a:α):AEMeasurable (bankJac p (g a)) (volume.restrict (B.part a.1)):=
      detDensity_ae (B.opn a.1) (B.measurable a.1) (B.sub a.1) (contDiffOn_pi.mpr fun j=>holomorphic_projection_smooth (gf.1 a) (p j))
    have mμ (p:Fin e→MvPolynomial (Fin n) ℂ) (a:α):AEMeasurable (bankJac p (g a)) (μ a):=
      (meas p a).mono_measure (Measure.restrict_mono (sp a) le_rfl)
    have sq (p:Fin e→MvPolynomial (Fin n) ℂ):(∑'a:α,∫⁻u,(bankJac p (g a) u)^2 ∂μ a)≠⊤:=by
      let F:Vec n→Vec e:=fun x j=>eval x (p j)
      have kc:IsCompact (F '' K):=compact.image (continuous_pi fun j=>(p j).continuous_eval)
      obtain ⟨D,bd⟩:=projected_area_domination S pr up p
      have h:=bd (fun a:α=>B.Ω a.1) s g (fun a=>B.opn a.1) (B.piece_meas compact.isClosed.measurableSet)
        (fun a=>(sp a).trans (B.sub a.1)) gf.1 (fun a=>(gf.2.1 a).mono (sp a)) (fun a u h=>gf.2.2.1 a (sp a h))
        (pairwise_disjoint_mono gf.2.2.2 (fun a=>image_mono (sp a))) (F '' K) kc.isClosed.measurableSet
        (fun a u h=>⟨g a u,h.2,rfl⟩)
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) kc.measure_ne_top) h
    let L:=fun g v=>bankJac p g v*bankJac q g v
    have loc:∀v f g,f=ᶠ[𝓝 v]g→L f v=L g v:=fun v f g h=>by simp only [L,bankJac_local p v f g h,bankJac_local q v f g h]
    rw [B.masked_lintegral compact.isClosed.measurableSet L loc (fun i j=>(meas p ⟨i,j⟩).mul (meas q ⟨i,j⟩))]
    apply ne_top_of_le_ne_top _ (countable_cauchy μ (fun a=>bankJac p (g a)) (fun a=>bankJac q (g a)) (mμ p) (mμ q))
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (sq p)) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (sq q))
  · have off (v:Vec e):¬Nonempty (FiberFrame S π v):=fun h=>hh ⟨v,h⟩
    simp [frameTrace,off]
end EAC.ResultI.Weighted15
end
