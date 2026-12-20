module
public import SKFreeRailSign

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro Set Finset ProbabilityTheory
open scoped ENNReal Classical
namespace SK
namespace ProjectedOverlap

variable {Γ β : ℝ}

private theorem s_invert {n : ℕ} (x : Cube n) (i : Fin n) :
    s (invertCube x) i = -s x i := by
  cases h : x i <;> norm_num [invertCube,s,h]

private theorem unroll_regular_invert (hb : 0≤β) (p : History 1) (t : ℝ) :
    unrollRail (invertRail (rail β p)) t = invertCube (unrollRail (rail β p) t) := by
  rw [unrollRail_eq _ _ (rail_stable hb p t)]
  exact unrollRail_eq _ _ ((rail_stable hb p t).mono fun _ h=>congrArg invertCube h)

private theorem sign_regular_invert (hb : 0≤β) (p : History 1) (t : ℝ) :
    spinRail (invertRail (rail β p)) t = -spinRail (rail β p) t := by
  rw [spinRail,unroll_regular_invert hb,s_invert]
  rfl

private theorem tile_regular_invert (hb : 0≤β) (p : History 1) (z : ℝ×ℝ) :
    tile (invertRail (rail β p)) z=tile (rail β p) z := by
  unfold tile overlap
  simp only [unroll_regular_invert hb,s_invert,neg_mul_neg]

private theorem mark_regular_invert (hb : 0≤β) (p : History 1) (K : Kern) :
    railMark K (invertRail (rail β p))=railMark K (rail β p) := by
  unfold railMark
  simp_rw [tile_regular_invert hb p]

private theorem spinVector_test_repr (f : ClockVector) (x : Rail 1) :
    inner ℝ f (spinVector x)=∫ t,f t*spinRail x t ∂clock := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(spinRail_mem x).coeFn_toLp] with t ht
  change inner ℝ (f t) ((spinRail_mem x).toLp _ t)=_
  simp [ht,mul_comm]

private theorem test_regular_invert (hb : 0≤β) (p : History 1) (f : ClockVector) :
    inner ℝ f (spinVector (invertRail (rail β p))) = -inner ℝ f (spinVector (rail β p)) := by
  simp_rw [spinVector_test_repr,sign_regular_invert hb,mul_neg,integral_neg]

private theorem test_flip_tame (f : ClockVector) :
    Tame (fun x=>inner ℝ f (spinVector x)) := by
  refine ⟨(measurable_pi_apply ()).comp (railFeature_meas (fun _ : Unit=>f)),‖f‖,?_⟩
  intro x
  simpa [spinVector_unit] using abs_real_inner_le_norm f (spinVector x)

private theorem rail_tame_neg {g : Rail 1→ℝ} (h : Tame g) : Tame (fun x=>-g x) := by
  simpa only [zero_sub] using (tame_sub (tame_const 0) h)

theorem actual_marked_ring_MGF_symmetry (hg : 0≤Γ) (hb : 0<β) (K : Kern) (f : ClockVector) :
    (∫ x,Real.exp (inner ℝ f (spinVector x)) ∂markedSite Γ β K) =
      ∫ x,Real.exp (-inner ℝ f (spinVector x)) ∂markedSite Γ β K := by
  have := freeSite_prob hg hb
  let V := railMark (n:=1) K
  let X (x : Rail 1) := inner ℝ f (spinVector x)
  let F (x : Rail 1) := Real.exp (V x)*Real.exp (X x)
  have hm := (tame_mul (tame_exp (rail_mark_tame K 1)) (tame_exp (test_flip_tame f))).1
  have hh : (∫ x,F x ∂freeSite Γ β) = ∫ x,F (invertRail x) ∂freeSite Γ β := by
    conv_lhs => rw [← invert_freeSite Γ β]
    exact integral_map (invertRail_meas 1).aemeasurable hm.aestronglyMeasurable
  have hr : (∫ x,F (invertRail x) ∂freeSite Γ β) =
      ∫ x,Real.exp (V x)*Real.exp (-X x) ∂freeSite Γ β := by
    apply integral_congr_ae
    unfold freeSite
    change ∀ᵐ x ∂(freeLoops 1 Γ β).map (rail β), F (invertRail x)=Real.exp (V x)*Real.exp (-X x)
    have hmeas : MeasurableSet {x | F (invertRail x)=Real.exp (V x)*Real.exp (-X x)} :=
      measurableSet_eq_fun (hm.comp (invertRail_meas 1))
        ((tame_mul (tame_exp (rail_mark_tame K 1)) (tame_exp (rail_tame_neg (test_flip_tame f)))).1)
    apply (ae_map_iff (rail_m (n:=1) β).aemeasurable hmeas).mpr
    filter_upwards with p
    simp [F,V,X,mark_regular_invert hb.le,test_regular_invert hb.le]

  change (∫ x,Real.exp (X x) ∂reweight (freeSite Γ β) V) =
    (∫ x,Real.exp (-X x) ∂reweight (freeSite Γ β) V)
  rw [reweight_int (rail_mark_tame _ _),reweight_int (rail_mark_tame _ _),hh,hr]

/-- The actual marked ring always has d=1 from spin inversion and
unit clock support. The strict d criterion is therefore unconditional
in the original high-temperature interval β<1. -/
theorem actual_marked_ring_MGF_1 (hg : 0≤Γ) (hb : 0<β) (K : Kern) (f : ClockVector) :
    (∫ x,Real.exp (inner ℝ f (spinVector x)) ∂markedSite Γ β K) ≤
      Real.exp (1/2*‖f‖^2) := by
  have := markedSite_prob hg hb K
  let X (x : Rail 1) := inner ℝ f (spinVector x)
  let ν := markedSite Γ β K
  have hx : Tame X := test_flip_tame f
  have hpos : Integrable (fun x=>Real.exp (X x)) ν := tame_int (tame_exp hx)
  have hneg : Integrable (fun x=>Real.exp (-X x)) ν := tame_int (tame_exp (rail_tame_neg hx))
  have hs := actual_marked_ring_MGF_symmetry hg hb K f
  have hC (x : Rail 1) : (Real.exp (X x)+Real.exp (-X x))/2 ≤ Real.exp (1/2*‖f‖^2) := by
    rw [← Real.cosh_eq]
    refine (Real.cosh_le_exp_half_sq (X x)).trans (Real.exp_le_exp.mpr ?_)
    have h : |X x|≤‖f‖ := by
      simpa [X,spinVector_unit] using abs_real_inner_le_norm f (spinVector x)
    rw [← sq_abs (X x)]
    nlinarith only [(sq_le_sq₀ (abs_nonneg (X x)) (norm_nonneg f)).mpr h]
  have hm := integral_mono ((hpos.add hneg).div_const 2) (integrable_const _) hC
  change (∫ x,(Real.exp (X x)+Real.exp (-X x))/2 ∂ν)≤_ at hm
  change (∫ x,Real.exp (X x) ∂ν)=(∫ x,Real.exp (-X x) ∂ν) at hs
  rw [integral_div,integral_add hpos hneg,integral_const,probReal_univ,one_smul,← hs] at hm
  change (∫ x,Real.exp (X x) ∂ν)≤_
  linarith only [hm]

theorem actual_highTemp_corrected_ring (hg : 0≤Γ) (hb : 0<β) (hβ : β<1) (K : Kern) :
    physicalF Γ β K=ringFree Γ β K := by
  apply physical_corrected_eq_ring_of_MGF hg hb K (d:=1) (by norm_num) (by simpa using hβ)
  exact actual_marked_ring_MGF_1 hg hb K

theorem actual_highTemp_ringState (hg : 0≤Γ) (hb : 0<β) (hβ : β<1) {D : Kern}
    (hD : D∈optimizerSet β (physicalF Γ β) 0) :
    physicalF Γ β (ringField β 1 D)=ringFree Γ β (ringField β 1 D) ∧ ringState Γ β 1 D := by
  apply unmarked_state_of_rail_MGF hg hb hD (d:=1) (by norm_num) (by simpa using hβ)
  exact actual_marked_ring_MGF_1 hg hb _

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.actual_marked_ring_MGF_symmetry
#print axioms SK.ProjectedOverlap.actual_highTemp_corrected_ring
#print axioms SK.ProjectedOverlap.actual_highTemp_ringState
