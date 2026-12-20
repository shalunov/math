module

public import SKR102MarkedGaussianRingPrior
public import SKDPhysical

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

variable {Γ β : ℝ} {n m d L : ℕ}

def r102MarkedBeforePair (Γ β : ℝ) (K : Kern) (J : Sample n) :=
  (clonePrimalMarkedDeleted Γ β K J).prod (ringLaw Γ β K)

def r102MarkedRestoredPair (Γ β : ℝ) (K : Kern) (J : Sample n) (g : Fin n→ℝ) :=
  reweight (r102MarkedBeforePair Γ β K J) (rowAction β g)

abbrev r102MarkedBathSample (Γ β : ℝ) (K : Kern) (J : Sample n) (d : ℕ) :=
  iidPaths (r102MarkedBeforePair Γ β K J) d

theorem r102_marked_deleted_probability (hg : 0≤Γ) (hb : 0<β) (K : Kern) (J : Sample n) :
    IsProbabilityMeasure (clonePrimalMarkedDeleted Γ β K J) :=
  (clone_primal_marked_restoration_positive hg hb K J 0).1

theorem r102_marked_before_probability (hg : 0≤Γ) (hb : 0<β) (K : Kern) (J : Sample n) :
    IsProbabilityMeasure (r102MarkedBeforePair Γ β K J) := by
  have := r102_marked_deleted_probability hg hb K J
  have := r102_marked_ring_probability hg hb K
  unfold r102MarkedBeforePair
  infer_instance

theorem r102_marked_restored_probability (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) (J : Sample n) (g : Fin n→ℝ) :
    IsProbabilityMeasure (r102MarkedRestoredPair Γ β K J g) := by
  have := r102_marked_before_probability hg hb K J
  exact reweight_prob _ (row_action_tame β g)

theorem r102_marked_pair_normalize (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) (J : Sample n) (g : Fin n→ℝ) :
    expoZ (r102MarkedBeforePair Γ β K J) (rowAction β g) =
      ∫ p, expoZ (ringLaw Γ β K) (fun t=>rowAction β g (p,t))
        ∂clonePrimalMarkedDeleted Γ β K J := by
  have := r102_marked_before_probability hg hb K J
  have := r102_marked_deleted_probability hg hb K J
  have := r102_marked_ring_probability hg hb K
  exact integral_prod _ (tame_int (tame_exp (row_action_tame β g)))

/-- The normalized residual-row reweight of the marked product pair
is the original physically marked joint restoration, samplewise. -/
theorem r102_marked_pair_ratio (hg : 0≤Γ) (hb : 0<β) (hn : 0<n)
    (K : Kern) (g : Sample (n+1)) {F : Rail (n+1)→ℝ} (hF : Tame F) :
    (∫ z,F (stitch β z) ∂r102MarkedRestoredPair Γ β K (bathBonds g) (freshRow g)) =
      ∫ p,F (rail β p) ∂clonePanelMarked Γ β 0 K g := by
  have := r102_marked_before_probability hg hb K (bathBonds g)
  have := r102_marked_deleted_probability hg hb K (bathBonds g)
  have := r102_marked_ring_probability hg hb K
  have := free_prob hg hb 1
  let c := expoZ (freeLoops 1 Γ β) (localMark β K)
  have hc : 0<c := expo_pos (local_tilt_tame β K 1)
  let μ := clonePrimalMarkedDeleted Γ β K (bathBonds g)
  let ν := ringLaw Γ β K
  let A (p : History n) (t : History 1) := rowAction β (freshRow g) (p,t)
  let T (p : History n) := expoZ ν (A p)
  let U (p : History n) := ∫ t, Real.exp (A p t)*F (stitch β (p,t)) ∂ν
  have rowV (p : History n) : Tame (A p) :=
    tame_row (row_action_tame β (freshRow g)) p
  have E (p : History n) : clonePrimalMarkedLastMass Γ β K (freshRow g) p = c*T p :=
    r102_marked_last_mass_ring hg hb K _ p
  have Q (p : History n) :
      (∫ t,F (stitch β (p,t)) ∂clonePrimalMarkedLastSite Γ β K (freshRow g) p) = U p/T p := by
    rw [r102_marked_last_site_ring hg hb, reweight_int (rowV p)]
  have v := row_action_tame β (freshRow g)
  have h := tame_mul (tame_exp v) (pair_tame (r:=stitch β) hF (stitch_m β))
  rw [r102MarkedRestoredPair,reweight_int v,r102_marked_pair_normalize hg hb,
    r102MarkedBeforePair,integral_prod _ (tame_int h),clone_primal_marked_restore_original hg hb hn K g hF]
  simp_rw [E,Q]
  change (∫ p,U p ∂μ)/(∫ p,T p ∂μ) =
    (∫ p,(c*T p)*(U p/T p) ∂μ)/(∫ p,c*T p ∂μ)
  have ee (p : History n) : (c*T p)*(U p/T p) = c*U p := by
    rw [mul_assoc,mul_div_cancel₀ _ (expo_pos (rowV p)).ne']
  simp_rw [ee,integral_const_mul]
  rw [mul_div_mul_left _ _ hc.ne']

theorem r102_marked_pair_path_law (hg : 0≤Γ) (hb : 0<β) (hn : 0<n)
    (K : Kern) (g : Sample (n+1)) :
    (r102MarkedRestoredPair Γ β K (bathBonds g) (freshRow g)).map (stitch β) =
      (clonePanelMarked Γ β 0 K g).map (rail β) := by
  have := r102_marked_restored_probability hg hb K (bathBonds g) (freshRow g)
  have := free_prob hg hb (n+1)
  have : IsProbabilityMeasure (clonePanelMarked Γ β 0 K g) := by
    rw [clone_primal_marked_law_as_reweight]
    exact reweight_prob _ (tame_add (tame_sum (F:=fun i p=>clockCoeff β p i*g i)
      fun i=>tame_mul (site_tame β i) (tame_const _)) (local_tilt_tame β K (n+1)))
  ext U m
  let F := U.indicator (1 : Rail (n+1)→ℝ)
  have f : Tame F := ⟨measurable_const.indicator m,1,fun z=>by
    by_cases h : z∈U <;> simp [F,h]⟩
  have e := r102_marked_pair_ratio hg hb hn K g f
  rw [←integral_map (stitch_m _).aemeasurable f.1.aestronglyMeasurable,
    ←integral_map (rail_m _).aemeasurable f.1.aestronglyMeasurable] at e
  unfold F at e
  rw [integral_indicator_one m,integral_indicator_one m] at e
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp e

theorem r102_marked_row_second_uniform (hg : 0≤Γ) (hb : 0<β) (hn : 0<n)
    (K : Kern) (J : Sample n) (m : ℕ) :
    Integrable (fun g=>∫ z,Real.exp (many (rowAction β g) z)^2 ∂r102MarkedBathSample Γ β K J m)
      (white (Fin n)) ∧
    (∫ g,∫ z,Real.exp (many (rowAction β g) z)^2 ∂r102MarkedBathSample Γ β K J m
      ∂white (Fin n)) ≤ Real.exp (2*(m:ℝ)^2*β^2) := by
  have := r102_marked_before_probability hg hb K J
  have e := exp_swap (μ:=r102MarkedBathSample Γ β K J m)
    (f:=fun g z=>2*many (rowAction β g) z)
    ((joint_row_action β n m).const_mul 2) (energy_tame β n m) (fun z=>row_laplace β z 2)
  have q : (fun g=>∫ z,Real.exp (many (rowAction β g) z)^2 ∂r102MarkedBathSample Γ β K J m) =
      fun g=>expoZ (r102MarkedBathSample Γ β K J m) (fun z=>2*many (rowAction β g) z) := by
    funext g
    simp [expoZ,two_mul,Real.exp_add,sq]
  rw [q]
  refine ⟨e.1,e.2.trans_le ?_⟩
  refine (integral_mono (μ:=r102MarkedBathSample Γ β K J m)
    (tame_int (tame_exp (energy_tame β n m)))
    (integrable_const (Real.exp (2*(m:ℝ)^2*β^2))) (fun z=>Real.exp_le_exp.mpr ?_)).trans_eq (by simp)
  unfold manyEnergy
  linarith [full_load_bound hn β z]

#print axioms SK.r102_marked_pair_path_law
#print axioms SK.r102_marked_pair_ratio
#print axioms SK.r102_marked_row_second_uniform
end SK
