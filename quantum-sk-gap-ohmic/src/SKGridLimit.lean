module
public import SKGridNorm

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

variable {Γ β ε η : ℝ} (hg : 0 ≤ Γ) (hb : 0 < β)

theorem volume_exp_zero {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto (fun n : ℕ => C * Real.exp (-(n*c))) atTop (𝓝 0) := by
  simpa only [Function.comp_def,mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hc)).const_mul C

include hg hb
theorem grid_speed (m : ℕ) (he : 0 < η) (hs : 4*(Γ*widthD β m+η) ≤ ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ d : Cube n → ℝ,
      (gibbsLoops d Γ β).real (badGrid β ε n m) ≤ 2^m * Real.exp (-(n*c)) := by
  obtain ⟨c,hc,h⟩ := activity_speed hg hb (widthD β m) η he
  refine ⟨c,hc,fun n hn d => ?_⟩
  have := gibbs_probability d hg hb.le
  let F := fun i : Cell m => tooMany n (Ioc (lo β i) (hi β i)) (Γ*widthD β m+η)
  have g : badGrid β ε n m ≤ᵐ[gibbsLoops d Γ β] (⋃ i, F i) := by
    filter_upwards [closed_history d Γ β] with p hp
    intro ht
    by_contra e
    have cap (a : Cell m) :
        (Jumps (Ioc (lo β a) (hi β a)) p:ℝ) ≤ n*(Γ*widthD β m+η) :=
      le_of_not_gt (fun w => e (Set.mem_iUnion.mpr ⟨a,w⟩))
    change p ∈ badGrid β ε n m at ht
    simp only [badGrid,badSquare,Set.mem_iUnion,Set.mem_ofPred_eq,missCell] at ht
    obtain ⟨i,j,t,it,v,jv,q⟩ := ht
    exact q.not_ge ((bilinear_error hn hb it jv p hp.1 cap).trans hs)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae g)).trans
    ((measureReal_iUnion_fintype_le F).trans ?_)
  refine (sum_le_sum (s := Finset.univ) (fun i _ => h n d _ (box_arc hb i))).trans_eq ?_
  simp [Cell]

theorem grid_small (m : ℕ) (he : 0 < η) (hs : 4*(Γ*widthD β m+η) ≤ ε) :
    Tendsto (fun n => (annealed n Γ β).real (badGrid β ε n m)) atTop (𝓝 0) := by
  obtain ⟨c,hc,h⟩ := grid_speed hg hb m he hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (volume_exp_zero hc (2^m)) (Eventually.of_forall fun _ => measureReal_nonneg)
    ((eventually_gt_atTop 0).mono fun n hn =>
      annealed_le hg hb.le (bad_grid_meas β ε n m) (h n hn))

theorem grid_law (m n : ℕ) (hn : 0 < n) (ε : ℝ) :
    (∫ g : Sample n, (∫ p, ({p : History n | ε < gridNorm β m p}).indicator
      (fun _ => (1:ℝ)) p ∂gibbsLoops (energy g) Γ β) ∂disorder n) =
        (annealed n Γ β).real (badGrid β ε n m) := by
  rw [norm_event hb hn,annealed_event hg hb.le (bad_grid_meas β ε n m)]
  exact integral_congr_ae (Eventually.of_forall fun _ => integral_indicator_one (bad_grid_meas β ε n m))

theorem grid_tightness (he : 0 < ε) :
    Tendsto (fun m => limsup (fun n => ∫ g : Sample n,
      (∫ p, ({p : History n | ε < gridNorm β m p}).indicator (fun _ => (1:ℝ)) p
        ∂gibbsLoops (energy g) Γ β) ∂disorder n) atTop) atTop (𝓝 0) := by
  have t := (((widthD_limit β).const_mul Γ).add_const (ε/8)).const_mul 4
  have e := t.eventually (ge_mem_nhds (by linarith : (4:ℝ)*(Γ*0+ε/8)<ε))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [e] with m hm
  have q := grid_small hg hb m (show (0:ℝ)<ε/8 by positivity) hm
  symm
  apply Tendsto.limsup_eq
  refine q.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (grid_law hg hb m n hn ε).symm

-- REPORTS
end SK
end
end
#check SK.volume_exp_zero
#print axioms SK.volume_exp_zero
#check SK.grid_speed
#print axioms SK.grid_speed
#check SK.grid_small
#print axioms SK.grid_small
#check SK.grid_law
#print axioms SK.grid_law
#check SK.grid_tightness
#print axioms SK.grid_tightness
