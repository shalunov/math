module

public import SKR102MarkedGaussianRandomTrial

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

variable {Γ β : ℝ} {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
variable {ω : ProbabilityMeasure GramPoint} {Y : P→GramPoint→ℝ}

theorem r102_marked_cavity_weight_majorize (hg : 0≤Γ) (hb : 0<β) (K D : Kern)
    (s y B : ℝ) (hB : ∀ t : History 1,|localMark β K t|≤B) :
    r102MarkedCavityWeight Γ hb K D s y ≤ Real.exp (2*B)*cavityW Γ hb D s y := by
  have := free_prob hg hb 1
  have k := local_tilt_tame β K 1
  have r : Tame (siteExponent hb D s y) := spin_bounded β ((β^2/2)•D) s y
  unfold r102MarkedCavityWeight ringLaw
  rw [r102_ring_expoz_additive k]
  apply (div_le_iff₀ (expo_pos k)).mpr
  have hZ : Real.exp (-B)≤expoZ (freeLoops 1 Γ β) (localMark β K) := by
    unfold expoZ
    refine (integral_mono (integrable_const (Real.exp (-B))) (tame_int (tame_exp k)) (fun p=>?_)).trans_eq' (by simp)
    change Real.exp (-B)≤Real.exp (localMark β K p)
    apply Real.exp_le_exp.mpr
    have a := (neg_le_abs (localMark β K p)).trans (hB p)
    linarith
  have hN : expoZ (freeLoops 1 Γ β) (fun p=>localMark β K p+siteExponent hb D s y p)≤
      Real.exp B*cavityW Γ hb D s y := by
    unfold cavityW
    simp only [expoZ]
    rw [←integral_const_mul]
    apply integral_mono (tame_int (tame_exp (tame_add k r))) ((tame_int (tame_exp r)).const_mul _)
    intro p
    change Real.exp (localMark β K p+siteExponent hb D s y p)≤Real.exp B*Real.exp (siteExponent hb D s y p)
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(le_abs_self (localMark β K p)).trans (hB p)])
  have hp : 0≤cavityW Γ hb D s y := (expo_pos r).le
  refine hN.trans ?_
  calc
    Real.exp B*cavityW Γ hb D s y =
        (Real.exp (2*B)*cavityW Γ hb D s y)*Real.exp (-B) := by
          rw [mul_right_comm,←Real.exp_add]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hZ (mul_nonneg (Real.exp_pos _).le hp)

theorem r102_marked_weight_joint_meas (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (hY : Measurable (Function.uncurry Y)) :
    Measurable (fun z : P×GramPoint=>r102MarkedOneW Γ hb K (Y z.1) z.2) := by
  simp_rw [r102MarkedOneW,r102_marked_cavity_weight_ratio hg hb]
  let A := fun z : P×GramPoint=>(clonePrimalMarkedLikelihoodCenter β K z.2.2,gramRadius z.2,Y z.1 z.2)
  have Am : Measurable A := by
    refine Measurable.prodMk ?_ ((measurable_snd.fst.norm.pow_const 2).prodMk hY)
    unfold clonePrimalMarkedLikelihoodCenter
    exact measurable_snd.snd.add measurable_const
  exact ((fieldW_cont hg hb).measurable.comp Am).div_const _

theorem r102_marked_field_mass_control (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (h : fieldMarginals hb ω.toMeasure μ Y) :
    ∀ᵐ g ∂μ,Integrable (r102MarkedOneW Γ hb K (Y g)) ω.toMeasure := by
  obtain ⟨B,hB⟩ := (local_tilt_tame β K 1).2
  have hm := r102_marked_weight_joint_meas hg hb K h.1
  filter_upwards [(field_mass_control hg h).2] with g a
  have m := hm.comp (measurable_const.prodMk measurable_id : Measurable (fun b : GramPoint=>(g,b)))
  refine (a.2.1.const_mul (Real.exp (2*B))).mono' m.aestronglyMeasurable ?_
  refine .of_forall fun b=>?_
  change ‖r102MarkedCavityWeight Γ hb K b.2 (gramRadius b) (Y g b)‖ ≤ Real.exp (2*B)*rowW Γ hb Y g b
  rw [Real.norm_eq_abs,abs_of_pos (r102_marked_cavity_weight_positive hg hb K b.2 (gramRadius b) (Y g b))]
  exact r102_marked_cavity_weight_majorize hg hb K b.2 (gramRadius b) (Y g b) B hB

#print axioms SK.r102_marked_cavity_weight_majorize
#print axioms SK.r102_marked_weight_joint_meas
#print axioms SK.r102_marked_field_mass_control
end SK
