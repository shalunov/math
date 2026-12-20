module

public import SKR102ActualMarkedAnnealedError

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

variable {Γ β : ℝ} {d m : ℕ}

theorem r102_marked_exact_joint_error (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    {M : ℕ→ℕ} {Λ : JointPanels} {ρ : ProbabilityMeasure CloneRetained}
    (hn : Tendsto M atTop atTop)
    (hΛ : ∀ d,Tendsto (fun k=>r102MarkedBeforePanelLaw hg hb K (M k) d) atTop (𝓝 (Λ d)))
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ))
    (r : Fin d↪ℕ) (w : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ) (v : ∀ p,|F p|≤1)
    (L : ℕ) (hL : 0<L) (B : ℝ) (hB : ∀ t : History 1,|localMark β K t|≤B) :
    (r102MarkedBatchValue Γ β K Λ w F L -
      ∫ x,finiteSiteTest F (markedRead r w x) ∂ρ.toMeasure)^2 ≤
      4*Real.exp (2*(d:ℝ)^2*β^2)/((Real.exp (-2*B))^(2*d)*L) := by
  have : NeZero L := ⟨hL.ne'⟩
  have e := r102_marked_actual_fixed_batch (Λ:=Λ) (L:=L) hg hb K w F hn (hΛ _)
  let G : CloneRetained→ᵇ ℝ := (finiteSiteTest F).compContinuous ⟨markedRead r w,marked_continuous r w⟩
  have a := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hρ G
  apply le_of_tendsto ((e.sub a).pow 2)
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with k hk
  exact r102_marked_actual_panel_error hg hb hk K r w (finiteSiteTest F) (finite_site_cap v) B hB

/-- First n→∞ on genuine same-mark laws, then drawing size L→∞.
No replacement by an unmarked selected limiting law. -/
theorem r102_marked_exact_joint_limit (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    {M : ℕ→ℕ} {Λ : JointPanels} {ρ : ProbabilityMeasure CloneRetained}
    (hn : Tendsto M atTop atTop)
    (hΛ : ∀ d,Tendsto (fun k=>r102MarkedBeforePanelLaw hg hb K (M k) d) atTop (𝓝 (Λ d)))
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (lastSpin (M k))) atTop (𝓝 ρ))
    (r : Fin d↪ℕ) (w : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ) (v : ∀ p,|F p|≤1) :
    Tendsto (r102MarkedBatchValue Γ β K Λ w F) atTop
      (𝓝 (∫ x,finiteSiteTest F (markedRead r w x) ∂ρ.toMeasure)) := by
  obtain ⟨B,hB⟩ := (local_tilt_tame β K 1).2
  let C := (Real.exp (-2*B))^(2*d)
  have t : Tendsto (fun L : ℕ=>4*Real.exp (2*(d:ℝ)^2*β^2)/(C*(L:ℝ))) atTop (𝓝 0) := by
    simp_rw [div_mul_eq_div_div]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have e := t.sqrt
  rw [Real.sqrt_zero] at e
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg) ?_ e
  filter_upwards [eventually_gt_atTop 0] with L u
  rw [Real.dist_eq,←Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (r102_marked_exact_joint_error hg hb K hn hΛ hρ r w F v L u B hB)

#print axioms SK.r102_marked_exact_joint_error
#print axioms SK.r102_marked_exact_joint_limit
end SK
