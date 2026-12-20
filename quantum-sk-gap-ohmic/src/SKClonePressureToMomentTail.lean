module
public import SKCloneGroupNormalizedEvent
public import SKCloneRestrictedPressure

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {n : ℕ} {R W : Type} [Fintype R] [Fintype W] {Γ β θ : ℝ}

theorem clone_restricted_partition_enreal (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (D : R×R→Kern) (ε θ : ℝ) (r : W→R)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0) (g : Sample n) :
    cloneActualGroupPartition Γ β θ g r (cloneExactGroupWindow β D ε) =
      ENNReal.ofReal (Real.exp ((n:ℝ)*cloneRestrictedSamplePressure Γ β θ D ε r g)) := by
  rw [clone_restricted_real_partition hΓ hβ hn D ε θ r hE g]
  unfold cloneActualGroupPartition
  have hU : IsProbabilityMeasure (freeLoops n Γ β) := free_prob hΓ hβ n
  have hP : IsProbabilityMeasure (cloneFreeGroup n R Γ β) := by
    unfold cloneFreeGroup
    infer_instance
  let f := fun p : R→History n=>cloneGroupAction β g p+
    (n:ℝ)*θ*clone_original_actual_empirical_moment β r p
  have hg : Tame (fun p : History n=>Gaction β g p) := ⟨G_meas β g,β*sizeD (energy g),G_bound hβ g⟩
  have ht : Tame (fun p : R→History n=>clone_original_actual_empirical_moment β r p) :=
    ⟨clone_empirical_moment_meas β r,1,clone_empirical_moment_cap hn β r⟩
  have hf : Tame f := tame_add
    (tame_sum fun a=>pair_tame hg (measurable_pi_apply a))
    (tame_mul (tame_const ((n:ℝ)*θ)) ht)
  have hi : Integrable (fun p=>Real.exp (f p)) (cloneFreeGroup n R Γ β) :=
    tame_int (tame_exp hf)
  exact (ofReal_integral_eq_lintegral_ofReal hi.restrict
    (ae_of_all _ (fun _=>(Real.exp_pos _).le))).symm

/-- True original sampled Gibbs tail in a group ball, in terms of
the two literal normalized sampled logs. Their eventual quenched
bounds may therefore be used without assuming annealed optimality. -/
theorem clone_exact_restricted_sample_tail (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n) (hθ : 0≤θ)
    (r : W→R) (D : R×R→Kern) (ε b : ℝ) (g : Sample n)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0) :
    Measure.pi (fun _ : R=>gibbsLoops (energy g) Γ β)
        (cloneExactGroupWindow β D ε ∩ {p | b<clone_original_actual_empirical_moment β r p}) ≤
      ENNReal.ofReal (Real.exp ((n:ℝ)*(cloneRestrictedSamplePressure Γ β θ D ε r g -
        (Fintype.card R:ℝ)*samplePressure Γ β 1 0 g 0-θ*b))) := by
  have hZ : 0<markedZ Γ β 0 g := volume_pos hΓ hβ 1 0 0 g
  have hd : ((markedZ Γ β 0 g)^Fintype.card R)⁻¹ =
      Real.exp (-(n:ℝ)*((Fintype.card R:ℝ)*samplePressure Γ β 1 0 g 0)) := by
    unfold samplePressure
    change ((markedZ Γ β 0 g)^Fintype.card R)⁻¹ =
      Real.exp (-(n:ℝ)*((Fintype.card R:ℝ)*(Real.log (markedZ Γ β 0 g)/(n:ℝ))))
    rw [show -(n:ℝ)*((Fintype.card R:ℝ)*(Real.log (markedZ Γ β 0 g)/(n:ℝ))) =
      -((Fintype.card R:ℝ)*Real.log (markedZ Γ β 0 g)) by
        have h : (n:ℝ)≠0:=Nat.cast_ne_zero.mpr hn.ne'
        field_simp,
      Real.exp_neg,Real.exp_nat_mul,Real.exp_log hZ]
  refine (clone_actual_group_moment_tail hΓ hβ hθ g r b
    (clone_exact_group_window_meas β D ε)).trans_eq ?_
  rw [clone_restricted_partition_enreal hΓ hβ hn D ε θ r hE g,hd,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add,← Real.exp_add]
  congr 2
  ring

theorem clone_exact_restricted_sample_gap (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n) (hθ : 0≤θ)
    (r : W→R) (D : R×R→Kern) (ε b η : ℝ) (g : Sample n)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0)
    (hGap : cloneRestrictedSamplePressure Γ β θ D ε r g -
      (Fintype.card R:ℝ)*samplePressure Γ β 1 0 g 0-θ*b≤-η) :
    Measure.pi (fun _ : R=>gibbsLoops (energy g) Γ β)
        (cloneExactGroupWindow β D ε ∩ {p | b<clone_original_actual_empirical_moment β r p}) ≤
      ENNReal.ofReal (Real.exp (-(n:ℝ)*η)) :=
  (clone_exact_restricted_sample_tail hΓ hβ hn hθ r D ε b g hE).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_left hGap (Nat.cast_nonneg _)).trans_eq (by ring : (n:ℝ)*(-η)=-(n:ℝ)*η))))

end SK
end
end
#print axioms SK.clone_restricted_partition_enreal
#print axioms SK.clone_exact_restricted_sample_tail
#print axioms SK.clone_exact_restricted_sample_gap
