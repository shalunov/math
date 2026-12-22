module
public import WeightedDiagonalRiesz15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical CompactlySupported
namespace EAC.ResultI.Weighted15.Fan
variable {n r:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- A genuine regular Radon measure for each residual diagonal of the
two-fan current. A single common ultrafilter works for all rows and tests;
for C∞ tests its value is the unique two-width current, not a choice. -/
theorem diagonal_measure {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    (π:Vec n→Vec ((r+1)+1)) (cl:CycleClosed S π) (p:Fin r→Normal14.BP n) (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ)
    (U:Ultrafilter ℕ) (late:(U:Filter ℕ)≤atTop):
    ∃ν:Measure (Vec n),ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      (∀g:C_c(Vec n,ℝ),Tendsto (fun m=>(leviAction S π p p (realCC g) (wall A (width m)) (wall B (width m))).re)
         U (𝓝 (∫x,g x ∂ν))) ∧ ∀g:C_c(Vec n,ℝ),Smooth (realCC g)→(wallCurrent S π p p (realCC g) A B).re=∫x,g x ∂ν:=by
  let M:=fun m=>mixedPositiveMap pr up π p A B (width_pos m) (width_pos m)
  have ub (m):width m≤1:=by unfold width;apply (div_le_iff₀ (by positivity)).mpr;linarith [Nat.cast_nonneg (α:=ℝ) m]
  have cv (g:C_c(Vec n,ℝ)):∃L:ℝ,Tendsto (fun m=>M m g) U (𝓝 L):=by
    obtain ⟨C,cn,bd⟩:=mixed_uniform_variation pr up π cl p p A B (tsupport (realCC g)) (realCC_compact g)
    obtain ⟨T,tb⟩:=(realCC_compact g).exists_bound_of_continuousOn (realCC_cont g).continuousOn
    have b (y):‖realCC g y‖≤max 0 T:=by
      by_cases m:y∈tsupport (realCC g)
      · exact (tb _ m).trans (le_max_right ..)
      · rw [image_eq_zero_of_notMem_tsupport m,norm_zero];exact le_max_left ..
    have inside:Metric.closedBall (0:ℝ) (max 0 T*C) ∈U.map (fun m=>M m g):=by
      change ∀ᶠ m in (U:Filter ℕ), M m g∈Metric.closedBall (0:ℝ) (max 0 T*C)
      apply Eventually.of_forall;intro m;rw [Metric.mem_closedBall,dist_zero_right]
      exact (Complex.abs_re_le_norm _).trans (bd _ _ (width_pos _) (ub _) (width_pos _) (ub _) _ (realCC_cont _) _ (le_max_left ..) b (fun _ no=>image_eq_zero_of_notMem_tsupport no))
    obtain ⟨l,_,lim⟩:=(isCompact_closedBall (0:ℝ) (max 0 T*C)).ultrafilter_le_nhds' (U.map fun m=>M m g) inside
    exact ⟨l,lim⟩
  choose l hl using cv
  let P:C_c(Vec n,ℝ)→ₚ[ℝ]ℝ:={
    toFun:=l
    map_add':=fun f g=>tendsto_nhds_unique (hl (f+g)) (by simpa only [map_add] using (hl f).add (hl g))
    map_smul':=fun c f=>tendsto_nhds_unique (hl (c • f)) (by simpa only [map_smul,smul_eq_mul,RingHom.id_apply] using (hl f).const_mul c)
    monotone':=fun f g h=>le_of_tendsto_of_tendsto' (hl f) (hl g) (fun i=>(M i).monotone h)}
  refine ⟨RealRMK.rieszMeasure P,inferInstance,inferInstance,?_ ,?_⟩
  · intro g;rw [RealRMK.integral_rieszMeasure];exact hl g
  · intro g gs;rw [RealRMK.integral_rieszMeasure]
    have a:=wall_current_limit S pr up π cl p p (realCC g) gs (realCC_compact g) A B width width width_pos width_pos width_lim width_lim
    exact tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp (a.mono_left late)) (hl g)
end EAC.ResultI.Weighted15.Fan
end
