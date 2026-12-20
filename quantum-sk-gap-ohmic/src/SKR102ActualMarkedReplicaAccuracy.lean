module

public import SKR102ActualMarkedFixedSizeLimit

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

variable {Γ β : ℝ} {n d m L : ℕ}

theorem r102_marked_replica_path_law (hg : 0≤Γ) (hb : 0<β) (hn : 0<n)
    (K : Kern) (g : Sample (n+1)) (d : ℕ) :
    (iidPaths (clonePanelMarked Γ β 0 K g) d).map (readMany d (rail β)) =
      (reweight (r102MarkedBathSample Γ β K (bathBonds g) d)
        (many (rowAction β (freshRow g)))).map (readMany d (stitch β)) := by
  have := r102_marked_restored_probability hg hb K (bathBonds g) (freshRow g)
  have := r102_marked_before_probability hg hb K (bathBonds g)
  have := free_prob hg hb (n+1)
  have : IsProbabilityMeasure (clonePanelMarked Γ β 0 K g) := by
    rw [clone_primal_marked_law_as_reweight]
    exact reweight_prob _ (tame_add (tame_sum (F:=fun i p=>clockCoeff β p i*g i)
      fun i=>tame_mul (site_tame β i) (tame_const _)) (local_tilt_tame β K (n+1)))
  rw [many_map _ _ (rail_m _),←r102_marked_pair_path_law hg hb hn K g,
    ←many_map _ d (stitch_m β),r102MarkedRestoredPair,iid_tilt (row_action_tame ..)]

def r102MarkedJointSuccessor (Γ β : ℝ) (K : Kern) (J : Sample n) (g : Fin n→ℝ)
    (F : (Fin d→Rail (n+1))→ℝ) :=
  (∫ z, Real.exp (many (rowAction β g) z)*F (readMany d (stitch β) z)
    ∂r102MarkedBathSample Γ β K J d) /
  expoZ (r102MarkedBathSample Γ β K J d) (many (rowAction β g))

theorem r102_marked_replica_successor (hg : 0≤Γ) (hb : 0<β) (hn : 0<n)
    (K : Kern) (g : Sample (n+1)) {F : (Fin d→Rail (n+1))→ℝ} (hF : Measurable F) :
    (∫ p,F (readMany d (rail β) p) ∂iidPaths (clonePanelMarked Γ β 0 K g) d) =
      r102MarkedJointSuccessor Γ β K (bathBonds g) (freshRow g) F := by
  have := r102_marked_before_probability hg hb K (bathBonds g)
  rw [←integral_map (read_many_meas _ (rail_m _)).aemeasurable hF.aestronglyMeasurable,
    r102_marked_replica_path_law hg hb hn K g,
    integral_map (read_many_meas _ (stitch_m _)).aemeasurable hF.aestronglyMeasurable,
    reweight_int (many_tame _ (row_action_tame ..))]
  rfl

/-- Uniform in the past path and fresh disorder: the marked conditional
row mass is bounded below by exp(-2B), where B is any a priori bound
on the literal one-site K action. No positivity or evenness needed. -/
theorem r102_marked_site_mass_floor (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) (g : Fin n→ℝ) (p : History n) (B : ℝ)
    (hB : ∀ t : History 1, |localMark β K t|≤B) :
    Real.exp (-2*B) ≤ expoZ (ringLaw Γ β K) (fun t=>rowAction β g (p,t)) := by
  have := free_prob hg hb 1
  have k := local_tilt_tame β K 1
  have r := tame_row (row_action_tame β g) p
  rw [ringLaw,r102_ring_expoz_additive k]
  apply (le_div_iff₀ (expo_pos k)).mpr
  have hZ : expoZ (freeLoops 1 Γ β) (localMark β K) ≤ Real.exp B := by
    unfold expoZ
    exact (integral_mono (tame_int (tame_exp k)) (integrable_const (Real.exp B))
      (fun t=>Real.exp_le_exp.mpr ((le_abs_self _).trans (hB t)))).trans_eq (by simp)
  have hN : Real.exp (-B) * restoreMass Γ β g p ≤
      expoZ (freeLoops 1 Γ β) (fun t=>localMark β K t+rowAction β g (p,t)) := by
    unfold restoreMass rawSite expoZ
    rw [←integral_const_mul]
    apply integral_mono ((tame_int (tame_exp r)).const_mul _)
      (tame_int (tame_exp (tame_add k r)))
    intro t
    change Real.exp (-B)*Real.exp (rowAction β g (p,t))≤
      Real.exp (localMark β K t+rowAction β g (p,t))
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have a := (neg_le_abs (localMark β K t)).trans (hB t)
    linarith
  refine (mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,show -2*B+B = -B by ring]
  exact (le_mul_of_one_le_right (Real.exp_pos _).le (restored_site_floor hg hb g p)).trans hN

theorem r102_marked_batch_mass_floor (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) (J : Sample n) (g : Fin n→ℝ) (d : ℕ) (B : ℝ)
    (hB : ∀ t : History 1, |localMark β K t|≤B) :
    (Real.exp (-2*B))^d ≤ expoZ (r102MarkedBathSample Γ β K J d) (many (rowAction β g)) := by
  have := r102_marked_before_probability hg hb K J
  have := r102_marked_deleted_probability hg hb K J
  have := r102_marked_ring_probability hg hb K
  rw [r102MarkedBathSample,many_mass,r102_marked_pair_normalize hg hb]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  have q := tame_avg (tame_exp (row_action_tame β g)) (ringLaw Γ β K)
  exact (by
    simpa only [expoZ,integral_const,probReal_univ,one_smul] using
      integral_mono (integrable_const (μ:=clonePrimalMarkedDeleted Γ β K J) (Real.exp (-2*B)))
        (tame_int q) (fun p=>r102_marked_site_mass_floor hg hb K g p B hB))

/-- Positive normalization may be rescaled before applying the exact
old finite batch-variance theorem. The ratio is unchanged; only its
second-moment bound is multiplied by c⁻². -/
theorem r102_draw_test_floor {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
    [NeZero L] {f g : P→ℝ} (v : Tame g) (u : Measurable f)
    (hp : ∀ p,0<g p) (c : ℝ) (hc : 0<c) (h : c≤∫ p,g p ∂μ) (e : ∀ p,|f p|≤1) :
    (∫ z,drawSquare μ (fun p=>g p*f p) g z ∂iidPaths μ L) ≤
      4*(∫ p,g p^2 ∂μ)/(c^2*L) := by
  let g' := fun p=>c⁻¹*g p
  have vg : Tame g' := tame_mul (tame_const _) v
  have hg' (p : P) : 0<g' p := mul_pos (inv_pos.mpr hc) (hp p)
  have h' : 1≤∫ p,g' p ∂μ := by
    simp only [g',integral_const_mul]
    have q := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)
    rwa [inv_mul_cancel₀ hc.ne'] at q
  have t := (draw_test_core (l:=L) (μ:=μ) vg u hg' h' e).2
  have I : (∫ p,g' p^2 ∂μ) = (c⁻¹)^2 * (∫ p,g p^2 ∂μ) := by
    simp only [g',mul_pow,integral_const_mul]
  have R (z : Fin L→P) : drawSquare μ (fun p=>g' p*f p) g' z =
      drawSquare μ (fun p=>g p*f p) g z := by
    unfold drawSquare
    have EE (p : P) : g' p*f p = c⁻¹*(g p*f p) := by unfold g';ring
    simp_rw [EE,g',integral_const_mul]
    rw [mul_div_mul_left _ _ (inv_ne_zero hc.ne')]
    congr 2
    have DD (w : P→ℝ) : drawMeanOf (fun p=>c⁻¹*w p) z = c⁻¹*drawMeanOf w z := by
      unfold drawMeanOf
      rw [←Finset.mul_sum,mul_div_assoc]
    unfold drawRatio
    rw [DD (fun p=>g p*f p),DD g,mul_div_mul_left _ _ (inv_ne_zero hc.ne')]
  simp_rw [R,I] at t
  have E : 4*((c⁻¹)^2*(∫ p,g p^2 ∂μ))/L =
      4*(∫ p,g p^2 ∂μ)/(c^2*L) := by
    have hL : (L:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    field_simp [hc.ne',hL]
  exact t.trans_eq E

theorem r102_marked_batch_variance [NeZero L] (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) (J : Sample n) (g : Fin n→ℝ)
    {F : (Fin d→Rail (n+1))→ℝ} (u : Measurable F) (v : ∀ p,|F p|≤1)
    (B : ℝ) (hB : ∀ t : History 1, |localMark β K t|≤B) :
    (∫ z,(physicalBatch β g F z-r102MarkedJointSuccessor Γ β K J g F)^2
      ∂iidPaths (r102MarkedBathSample Γ β K J d) L) ≤
      4*(∫ z,Real.exp (many (rowAction β g) z)^2 ∂r102MarkedBathSample Γ β K J d) /
        ((Real.exp (-2*B))^(2*d)*L) := by
  have := r102_marked_before_probability hg hb K J
  have e := r102_draw_test_floor (L:=L) (μ:=r102MarkedBathSample Γ β K J d)
    (tame_exp (many_tame d (row_action_tame β g))) (u.comp (read_many_meas d (stitch_m β)))
    (fun _=>Real.exp_pos _) _ (pow_pos (Real.exp_pos _) _) (r102_marked_batch_mass_floor hg hb K J g d B hB)
    (fun _=>v _)
  simpa only [drawSquare,physicalBatch,r102MarkedJointSuccessor,expoZ,←pow_mul,mul_comm d 2,Function.comp_apply] using e

#print axioms SK.r102_marked_replica_path_law
#print axioms SK.r102_marked_replica_successor
#print axioms SK.r102_marked_site_mass_floor
#print axioms SK.r102_marked_batch_mass_floor
#print axioms SK.r102_draw_test_floor
#print axioms SK.r102_marked_batch_variance
end SK
