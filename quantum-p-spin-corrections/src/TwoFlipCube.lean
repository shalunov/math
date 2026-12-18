module

public import TwoFlipTrial
public import TrialCoefficient
public import Paper3.Product

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Interval Topology
namespace Paper3.UnfrozenTwoFlip

theorem folded_fiber {L s : ℝ} (hs : s ∈ Icc 0 L) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0:ℝ)..L, f (min |t-s| (L-|t-s|))) = 2 * ∫ x in (0:ℝ)..L/2, f x := by
  let g : ℝ → ℝ := fun x => f (min x (L-x))
  have hg : Continuous g := hf.comp (continuous_id.min (continuous_const.sub continuous_id))
  have hsym (x : ℝ) : g (L-x) = g x := by simp [g,min_comm]
  let H : ℝ → ℝ := fun u => ∫ x in (0:ℝ)..u, g x
  have hsplit (u : ℝ) : H (L-u) + H u = H L := by
    have hr := intervalIntegral.integral_comp_sub_left (a:=u) (b:=L) g L
    simp only [hsym, sub_self] at hr
    change (∫ x in (0:ℝ)..L-u, g x) + (∫ x in (0:ℝ)..u, g x) = ∫ x in (0:ℝ)..L, g x
    rw [← hr, add_comm, intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have hmid := hsplit (L/2)
  rw [show L-L/2=L/2 by ring] at hmid
  have hsmall : H (L/2) = ∫ x in (0:ℝ)..L/2, f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith [hs.1,hs.2] : 0 ≤ L/2)] at hx
    exact congrArg f (min_eq_left (by linarith [hx.2] : x ≤ L-x))
  have hleft : (∫ t in (0:ℝ)..s, g |t-s|) = H s := by
    calc _ = ∫ t in (0:ℝ)..s, g (s-t) := by
           apply intervalIntegral.integral_congr
           intro t ht
           rw [uIcc_of_le hs.1] at ht
           change g |t-s| = g (s-t)
           rw [abs_of_nonpos (sub_nonpos.mpr ht.2),neg_sub]
         _ = _ := by simpa [H] using intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=s) g s
  have hright : (∫ t in s..L, g |t-s|) = H (L-s) := by
    calc _ = ∫ t in s..L, g (t-s) := by
           apply intervalIntegral.integral_congr
           intro t ht
           rw [uIcc_of_le hs.2] at ht
           change g |t-s| = g (t-s)
           rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
         _ = _ := by simpa [H] using intervalIntegral.integral_comp_sub_right (a:=s) (b:=L) g s
  have hcont : Continuous (fun t : ℝ => g |t-s|) := hg.comp (continuous_id.sub continuous_const).abs
  change (∫ t in (0:ℝ)..L, g |t-s|) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 s) (hcont.intervalIntegrable s L),hleft,hright,←hsmall]
  linarith [hsplit s]

/-- Exact Pass4 unordered two-clock cube, with the 2! not yet divided out. -/
theorem actual_cube_fold {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ u, f (min |u 1-u 0| (L-|u 1-u 0|)) ∂Paper3.cube L 1) =
    2 * L * ∫ x in (0:ℝ)..L/2, f x := by
  let μ : Measure ℝ := volume.restrict (Icc 0 L)
  let F : ℝ × ℝ → ℝ := fun q => f (min |q.2-q.1| (L-|q.2-q.1|))
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hint : Integrable F (μ.prod μ) := by
    dsimp [μ]; rw [Measure.prod_restrict]
    exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hto : ∀ s ∈ Icc 0 L, (∫ t, F (s,t) ∂μ) = 2 * ∫ x in (0:ℝ)..L/2, f x := by
    intro s hs
    dsimp [μ,F]
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hL]
    exact folded_fiber hs f hf
  change (∫ u, F (MeasurableEquiv.finTwoArrow u) ∂Measure.pi (fun _ : Fin 2 => μ)) = _
  rw [(measurePreserving_finTwoArrow μ).integral_comp' F,integral_prod F hint]
  calc _ = ∫ _ in Icc (0:ℝ) L, (2 * ∫ x in (0:ℝ)..L/2, f x) := by
             apply setIntegral_congr_fun measurableSet_Icc
             exact hto
       _ = _ := by
             rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
             simp [intervalIntegral.integral_const,smul_eq_mul]; ring

theorem actual_cube_active {p L : ℝ} (hp : 0<p) (hL : 0<L) (G : ℝ) :
  (G^2/2) * (∫ u, Real.exp (-(p*L)*min |u 1-u 0| (L-|u 1-u 0|)) ∂Paper3.cube L 1) =
    activeMass p L G := by
  rw [actual_cube_fold hL.le (fun x => Real.exp (-(p*L)*x)) (by fun_prop)]
  have h := twoFlip_partition hL hp G
  rw [twoFlip_fold hL.le (fun x => Real.exp (-(p*L)*x)) (by fun_prop)] at h
  unfold activeMass
  linarith

end Paper3.UnfrozenTwoFlip
