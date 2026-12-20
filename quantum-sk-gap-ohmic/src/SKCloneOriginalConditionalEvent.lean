module
public import SKCloneSiteRestoration
public import SKCloneActualMixedPins

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {n : ℕ}
variable {R : Type*}

theorem clone_cross_scaled_joint (β : ℝ) (i j : R) :
    Measurable (fun z : (R→History n)×(ℝ×ℝ)=>crossQ β (z.1 i) (z.1 j) z.2) := by
  unfold crossQ overlap
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro k _
  have h₁ : Measurable (fun z : (R→History n)×(ℝ×ℝ)=>(z.1 i,β*z.2.1)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk (measurable_const.mul measurable_snd.fst)
  have h₂ : Measurable (fun z : (R→History n)×(ℝ×ℝ)=>(z.1 j,β*z.2.2)) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk (measurable_const.mul measurable_snd.snd)
  exact ((spin_joint n k).comp h₁).mul ((spin_joint n k).comp h₂)

theorem clone_cross_block_distance_exact (β : ℝ) (p r : History n) (D : Kern) :
    ‖Rblock β p r-D‖^2=∫ x,(crossQ β p r x-D x)^2 ∂clock2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (Rblock β p r) D,(cross_mem β p r).coeFn_toLp] with x hx hr
  rw [Real.inner_apply,hx,Pi.sub_apply,Rblock,hr,sq]

theorem clone_cross_block_ball_meas (β : ℝ) (i j : R) (D : Kern) :
    Measurable (fun p : R→History n=>‖Rblock β (p i) (p j)-D‖) := by
  have h : Measurable (fun p : R→History n=>∫ x,(crossQ β (p i) (p j) x-D x)^2 ∂clock2) := by
    have hh := ((clone_cross_scaled_joint (n:=n) β i j).sub ((Lp.stronglyMeasurable D).measurable.comp measurable_snd)).pow_const 2
    exact hh.stronglyMeasurable.integral_prod_right.measurable
  have hs : Measurable fun p : R→History n=>Real.sqrt (∫ x,(crossQ β (p i) (p j) x-D x)^2 ∂clock2) :=
    Real.continuous_sqrt.measurable.comp h
  simpa only [← clone_cross_block_distance_exact,Real.sqrt_sq_eq_abs,abs_norm] using hs

def clone_original_ball_test {ι : Type*} [Fintype ι] (i j : ι→R)
    (D : ι→Kern) (ε : ι→ℝ) (T : R×R→Kern) : ℝ :=
  if ∀ k,‖T (i k,j k)-D k‖<ε k then 1 else 0

theorem clone_original_ball_test_meas {ι : Type*} [Fintype ι]
    (β : ℝ) (i j : ι→R) (D : ι→Kern) (ε : ι→ℝ) :
    Measurable (fun p : R→History n=>
      clone_original_ball_test i j D ε (clone_original_full_overlap_panel β p)) := by
  unfold clone_original_ball_test
  have hS : MeasurableSet {p : R→History n | ∀ k, ‖Rblock β (p (i k)) (p (j k)) - D k‖ < ε k} := by
    have hE : {p : R→History n | ∀ k, ‖Rblock β (p (i k)) (p (j k)) - D k‖ < ε k} =
        (⋂ k,{p : R→History n | ‖Rblock β (p (i k)) (p (j k)) - D k‖ < ε k}) := by
      ext p
      simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    rw [hE]
    exact MeasurableSet.iInter fun k=>measurableSet_lt (clone_cross_block_ball_meas β (i k) (j k) (D k)) measurable_const
  exact Measurable.ite hS measurable_const measurable_const

/-- Exact finite conditional numerator for the actual full
    Hilbert-overlap ball event used in an equal-group comparison.
    In particular this is not conditioning on its time average. -/
theorem clone_original_ball_restoration_numerator {ι J : Type*} [Fintype R] [Fintype ι] [Fintype J]
    {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) (a : ℝ) (K : Kern)
    (i j : ι→R) (D : ι→Kern) (ε : ι→ℝ) (r : J→R) (v : Fin n) :
    clone_original_annealed_site_test Γ β a K r
      (fun _ p=>clone_original_ball_test i j D ε (clone_original_full_overlap_panel β p)) v =
    ∫ g : Sample n,∫ p : R→History n,clone_original_ball_test i j D ε (clone_original_full_overlap_panel β p) *
      clone_original_actual_empirical_moment β r p
      ∂Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g) ∂disorder n := by
  apply clone_actual_site_restoration_to_empirical hΓ hβ a K r _ (clone_original_ball_test_meas β i j D ε)
    (C:=1) zero_le_one _ v
  intro p
  unfold clone_original_ball_test
  split <;> norm_num

end SK
end
end
#print axioms SK.clone_cross_block_ball_meas
#print axioms SK.clone_original_ball_restoration_numerator
