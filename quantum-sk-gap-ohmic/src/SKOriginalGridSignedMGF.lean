module
public import SKR102RailCovSusceptibility
public import SKFiniteSignedCovariance
public import SKCurrentActualGKS
public import SKR102RingZeroBias

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK.ProjectedOverlap
open SK.RandomCurrent

section Finite
variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I]

private theorem spinset_character (A : Finset I) (σ : I → Bool) :
    character (fun i => if i∈A then (1:ZMod 2) else 0) σ =
      ∏ i∈A,RandomCurrent.sign (σ i) := by
  classical
  unfold character
  simp only [apply_ite (fun z : ZMod 2=>z.val),ZMod.val_one,ZMod.val_zero,
    pow_ite, pow_one,pow_zero]
  rw [← Finset.prod_filter]
  simp

theorem actual_Ising_zero_monomial (s t : E → I) {J : E → ℝ} (hJ : ∀ e,0≤J e)
    (A : Finset I) : 0≤weightedBiasAvg s t J (fun _=>0)
      (fun σ=>∏ i∈A,RandomCurrent.sign (σ i)) := by
  have h := actual_normalized_monomial_nonneg s t hJ (fun i=>if i∈A then 1 else 0)
  simpa only [isingSpinSum,spinset_character,character_zero,one_mul,weightedBiasAvg,
    biasedAction,zero_mul,Finset.sum_const_zero,add_zero,mul_assoc] using h

private theorem weighted_positive_ray (s t : E → I) (J : E → ℝ)
    (w : I → ℝ) (u : ℝ) (F : (I→Bool)→ℝ) :
    let X (σ : I→Bool) := ∑ i,|w i| * RandomCurrent.sign (σ i)
    weightedBiasAvg s t J (fun _=>0) (fun σ=>F σ*Real.exp (u*X σ)) /
      weightedBiasAvg s t J (fun _=>0) (fun σ=>Real.exp (u*X σ)) =
      weightedBiasAvg s t J (fun i=>u*|w i|) F := by
  dsimp only
  let X (σ : I→Bool) := ∑ i,|w i| * RandomCurrent.sign (σ i)
  have a (σ : I→Bool) :
      biasedAction s t J (fun i => u*|w i|) σ =
        biasedAction s t J (fun _=>0) σ+u*X σ := by
    unfold biasedAction
    simp only [zero_mul,Finset.sum_const_zero,add_zero,X,Finset.mul_sum,mul_assoc]
  have z : (∑ σ : I→Bool,Real.exp (biasedAction s t J (fun _=>0) σ)) ≠ 0 := by
    apply ne_of_gt
    exact Finset.sum_pos (fun σ _=>Real.exp_pos _) Finset.univ_nonempty
  unfold weightedBiasAvg
  rw [div_div_div_cancel_right₀ z]
  simp_rw [a,Real.exp_add]
  congr 1
  · exact Finset.sum_congr rfl (fun σ _=>by ring)
  · exact Finset.sum_congr rfl (fun σ _=>by ring)

end Finite

variable {Γ β : ℝ}

theorem r102_pin_in_own_cell (k : ℕ) (i : Fin (k+1)) :
    r102GridPin k i ∈ r102GridCell k i := by
  change roundTime k (r102GridPin k i)=r102GridPin k i
  unfold roundTime r102GridPin
  have h : ((i:ℝ)+1)/((k:ℝ)+1)*((k:ℝ)+1)=(((i.val:ℤ)+1:ℤ):ℝ) := by
    push_cast
    field_simp
  rw [h,Int.ceil_intCast]
  push_cast
  rfl

/-- Exact finite grid interface for same-interaction domination.
Only sitewise nonnegative fields occur, including arbitrary cell
coefficients of the signed original L² probe. -/
def R102GridSameBiasBound (Γ β : ℝ) (K : Kern) : Prop :=
  ∀ k u l, (r102GridPinSet k).sort (· ≤ ·) = u::l →
    let E := r102BackboneEdges β k u u l
    ∀ h : Fin (k+1)→ℝ, (∀ i,0≤h i) → ∀ x y,
      biasedConnected (r102IsingLeft E) (r102IsingRight E) (r102IsingCoupling Γ K E) h x y ≤
      r102FiniteG Γ K E x y

theorem actual_grid_rail_MGF_of_same_bias (hg : 0<Γ) (hb : 0<β) (K : Kern)
    (hK : ∀ᵐ u ∂clock2,0≤K u) (hcmp : R102GridSameBiasBound Γ β K)
    (f : ClockVector) (k : ℕ) :
    r102MeshRailMGF Γ β K f k ≤
      Real.exp ((∑ ij,|r102GridRailTest f k ij.1| * |r102GridRailTest f k ij.2| *
        r102GridCov Γ β K k ij)/2) := by
  have := free_prob hg.le hb 1
  obtain ⟨u,l,hs⟩ := r102_sorted_grid_nonempty k
  let : DecidableEq (Fin (k+1)) := instDecidableEqFin (k+1)
  let E := r102BackboneEdges β k u u l
  let J := r102IsingCoupling Γ K E
  let a := r102IsingLeft E
  let b := r102IsingRight E
  let σ (p : R102GridStates k) (i : Fin (k+1)) := RandomCurrent.sign (p i)
  let w := r102GridRailTest f k
  let C := r102GridCov Γ β K k
  let V := r102MeshMark (n:=1) β K k
  let μ := freeLoops 1 Γ β
  let W := reweight μ V
  let ν := W.map (r102GridSample β k)
  have eV : r102MeshTilt β 0 K k=V := by funext p; simp [V,r102MeshTilt,r102MeshBias]
  have eB : r102IsingBias β 0 k=fun _=>0 := by funext i; simp [r102IsingBias]
  have hW : Tame V := by
    refine ⟨r102_mesh_mark_meas β K k, (1:ℕ) * (∫ z, |K z| ∂clock2),?_⟩
    exact r102_mesh_mark_cap β K k
  have : IsProbabilityMeasure W := reweight_prob μ hW
  have : IsProbabilityMeasure ν := ((Measure.isProbabilityMeasure_map_iff (r102_grid_sample_meas β k).aemeasurable).2 inferInstance)
  have eν (F : R102GridStates k→ℝ) :
      (∫ p,F p ∂ν)=weightedBiasAvg a b J (fun _=>0) F := by
    rw [show ν=W.map (r102GridSample β k) from rfl,
      integral_map (r102_grid_sample_meas β k).aemeasurable (measurable_of_countable F).aestronglyMeasurable]
    change (∫ p,F (r102GridSample β k p) ∂reweight μ V)=_
    rw [reweight_int hW,← eV,← eB]
    exact r102_actual_ising_normalized hg hb 0 K k hs F
  have hu : u∈r102GridPinSet k := r102_sort_grid_mem k (by rw [hs]; exact List.mem_cons_self)
  have hl : ∀ t∈l,t∈r102GridPinSet k :=
    fun t ht=>r102_sort_grid_mem k (by rw [hs]; exact List.mem_cons_of_mem u ht)
  have ho : (u::l).Pairwise (·<·) := by rw [← hs]; exact r102_sorted_grid_strict k
  have hJ : ∀ e,0≤J e :=
    r102_actual_ising_coupling_nonneg hg hK E (r102_backbone_duration_pos hb k hu hu hl ho)
  have ec (ij : Fin (k+1)×Fin (k+1)) : C ij=r102FiniteG Γ K E ij.1 ij.2 := by
    exact r102_actual_ising_zero_bias hg hb K k hs
      (r102_pin_in_own_cell k ij.1) (r102_pin_in_own_cell k ij.2)
  have em : r102MeshRailMGF Γ β K f k =
      ∫ p,Real.exp (∑ i,w i*σ p i) ∂ν := by
    change _ = ∫ p,Real.exp (∑ i,w i*σ p i) ∂W.map (r102GridSample β k)
    rw [integral_map (r102_grid_sample_meas β k).aemeasurable
      (measurable_of_countable (fun p=>Real.exp (∑ i,w i*σ p i))).aestronglyMeasurable]
    change _ = ∫ p,Real.exp (∑ i,w i*σ (r102GridSample β k p) i) ∂reweight μ V
    rw [reweight_int hW]
    unfold r102MeshRailMGF expoZ
    congr 1
    apply integral_congr_ae
    filter_upwards with p
    rw [Real.exp_add,r102_mesh_railTest_grid]
    rfl
  rw [em]
  have hm (F : R102GridStates k→ℝ) :
      (∫ p,F p ∂ν)=∑ p,ν.real {p}*F p := by
    simpa only [smul_eq_mul] using integral_fintype (Integrable.of_finite (μ:=ν) (f:=F))
  let p (y : R102GridStates k) := ν.real {y}
  let X (y : R102GridStates k) := ∑ i,|w i| * σ y i
  have mean (t : ℝ) (F : R102GridStates k→ℝ) :
      finiteTiltMean p X t F = weightedBiasAvg a b J (fun i=>t*|w i|) F := by
    unfold finiteTiltMean rayMoment
    simp only [pow_zero,mul_one]
    have e (y : R102GridStates k) :
        p y*F y*Real.exp (t*X y)=ν.real {y}*(F y*Real.exp (t*X y)) := by unfold p; ring
    simp_rw [e]
    rw [← hm (fun y=>F y*Real.exp (t*X y)),
      ← hm (fun y=>Real.exp (t*X y)),eν,eν]
    exact weighted_positive_ray a b J w t F
  refine finite_Ising_signed_of_cov_dom ν σ (measurable_of_countable σ)
    (fun y i=>by cases h:y i <;> simp [σ,h,RandomCurrent.sign])
    (fun A=>by rw [eν]; exact actual_Ising_zero_monomial a b hJ A)
    (fun i=>by rw [eν]; exact r102_ising_magnetization_zero a b J i)
    w C le_rfl ?_
  dsimp only
  intro t ht ij
  change finiteTiltMean p X t (fun y=>σ y ij.1*σ y ij.2) -
      finiteTiltMean p X t (fun y=>σ y ij.1)*finiteTiltMean p X t (fun y=>σ y ij.2)≤C ij
  simp_rw [mean]
  rw [ec]
  exact hcmp k u l hs (fun i=>t*|w i|) (fun _=>mul_nonneg ht.1 (abs_nonneg _)) ij.1 ij.2

end SK.ProjectedOverlap
end
end
#print axioms SK.ProjectedOverlap.actual_Ising_zero_monomial
#print axioms SK.ProjectedOverlap.actual_grid_rail_MGF_of_same_bias
