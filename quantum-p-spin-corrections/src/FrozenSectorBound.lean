module

public import FrozenFiniteCover
public import FrozenEntropyCell
public import FrozenStaticSigns

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped Classical ENNReal Topology
namespace Paper3.FrozenFraction
open Paper3.FrozenShort Paper3.Lap Paper3.Interp Paper3.Thermo Paper3.Cut
variable {n p : ℕ} {L Γ θ d e e' : ℝ}

theorem normSector_is_cell (g : Couplings n p) (E : Set (Paths n)) (y : Spin n) :
    normSector L Γ g E y=pathTrace (cellMeasure L Γ E y) L g := (cell_trace E y g).symm

theorem normSector_meas (hL : 0≤L) (hΓ : 0≤Γ) (E : Set (Paths n)) (y : Spin n) :
    Measurable (fun g : Couplings n p=>normSector L Γ g E y) := by
  have := shape_probability hL hΓ
  simp_rw [normSector_is_cell]
  exact trace_meas _ _

theorem drop_positive_static (hL : 0<L) (hΓ : 0≤Γ)
    {E : Set (Paths n)} (he : MeasurableSet E) (y : Spin n) (g : Couplings n p) :
    normSector L Γ g (E∩positiveStaticSet n) y=normSector L Γ g E y := by
  unfold normSector
  rw [← integral_indicator (he.inter (positiveStaticSet_meas n)),← integral_indicator he]
  apply integral_congr_ae
  filter_upwards [positiveStaticSet_ae hL hΓ (n:=n)] with w hw
  by_cases hz : w∈E <;> simp [hz,hw]

theorem normSector_annealed (hL : 0≤L) (hΓ : 0≤Γ) (E : Set (Paths n)) (y : Spin n) :
    Integrable (fun g : Couplings n p=>normSector L Γ g E y) (disorder n p) ∧
    (∫ g,normSector L Γ g E y ∂disorder n p) = integralZ (shapeProb L Γ) p L E := by
  have := shape_probability hL hΓ
  let m := cellMeasure L Γ E y
  have hi := annealed_fubini m p hL
  simp_rw [normSector_is_cell]
  refine ⟨hi.integral_prod_right,?_⟩
  have ha := (integral_prod_symm _ hi).symm.trans
    ((integral_prod _ hi).trans (integral_congr_ae (ae_of_all _ (cov_half p L))))
  change (∫ g,pathTrace m L g ∂disorder n p) = _
  rw [show (∫ g,pathTrace m L g ∂disorder n p) = ∫ w,Real.exp (actionCov p L w w/2) ∂m from ha]
  unfold m cellMeasure integralZ Lap.weight
  rw [integral_map (turns_meas y).aemeasurable
    ((diagonal_meas n p L).div_const 2).exp.aestronglyMeasurable]
  simp_rw [cov_turns_same]

theorem norm_tail_frac (_hn : 0<n) (hL : 0≤L) (hΓ : 0≤Γ) (hθ : 0<θ) (hθ' : θ≤1)
    {E : Set (Paths n)} (y : Spin n) {b : ℝ}
    (he : integralZ (shapeProb L Γ) p L E≤Real.exp ((n:ℝ)*b)) :
    Integrable (fun g : Couplings n p=>(normSector L Γ g E y)^θ) (disorder n p) ∧
    (∫ g,(normSector L Γ g E y)^θ ∂disorder n p)≤Real.exp ((n:ℝ)*θ*b) := by
  obtain ⟨hi,hE⟩ := normSector_annealed (p:=p) hL hΓ E y
  let Z : Couplings n p→ℝ := fun g=>normSector L Γ g E y
  have hI : Integrable (fun _ : Couplings n p=>Real.exp (θ*0)) (disorder n p) := integrable_const _
  have hX : (∫ _ : Couplings n p,Real.exp (θ*0) ∂disorder n p)≤1 := by simp
  obtain ⟨hI',hM⟩ := fractional_tilt (X:=fun _=>0) (Z:=Z)
    hθ hθ' (by norm_num : (0:ℝ)<1) (Real.exp_pos ((n:ℝ)*b))
    (normSector_meas hL hΓ E y) (fun g=>normSector_nn g E y) hI
    (by simpa [Z] using hi) hX (by simpa [Z,hE] using he)
  refine ⟨hI',hM.trans_eq ?_⟩
  rw [Real.one_rpow,one_mul,← Real.exp_mul]
  congr 1; ring

theorem positive_mesh {ε : ℝ} (hL : 0<L) (he : e<e') (hε : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ 4*modulusE L p δ≤L^2*(e'-e) ∧
      modulusE L p δ+(L+δ)*δ≤ε := by
  let J (δ : ℝ) := modulusE L p δ
  have hh : Continuous J := by unfold J modulusE; fun_prop
  have ha := ((hh.tendsto 0).eventually_lt_const
    (show J 0<L^2*(e'-e)/4 by unfold J modulusE; simp only [mul_zero,zero_add,zero_div]; positivity))
  have hc : Continuous (fun δ=>J δ+(L+δ)*δ) := hh.add ((continuous_const.add continuous_id).mul continuous_id)
  have hb := ((hc.tendsto 0).eventually_lt_const
    (show J 0+(L+0)*0<ε by unfold J modulusE; simpa using hε))
  obtain ⟨δ,⟨ha',hb'⟩,hδ⟩ := ((((ha.and hb).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0))).exists)
  exact ⟨δ,hδ,by change J δ < _ at ha'; unfold J at ha'; linarith, hb'.le⟩

/-- Uniform finite-size basic fractional estimate on the exact physical
    shorter-circle crop, before reinstating the fair majority weights. -/
theorem sector_finite_bound (hp : 0<p) (hL : 0<L) (hΓ : 0≤Γ) (hθ : 0<θ) (hθ' : θ≤1)
    (hd : d≤1/2) (he : e<e') {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 0<n → ∀ y : Spin n,
      let E := OpenGlue.warmFeatureCrop (n:=n) p L d e
      Integrable (fun g : Couplings n p=>(normSector L Γ g E y)^θ) (disorder n p) ∧
      (∫ g,(normSector L Γ g E y)^θ ∂disorder n p)≤
        C*Real.exp ((n:ℝ)*θ*(normalizedScore L Γ p θ d e'+ε)) := by
  let μ := shapeProb L Γ
  have : IsProbabilityMeasure μ := shape_probability hL.le hΓ
  let b := normalizedScore L Γ p θ d e'
  obtain ⟨δ,hδ,hgap,herr⟩ := positive_mesh (p:=p) hL he hε
  obtain ⟨k,hk⟩ := loss_cost μ p hL.le b hδ
  obtain ⟨ι,inst,Y,hY⟩ := bin_net k hδ
  obtain ⟨S,hS,hfin,hcov⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=L)).finite_cover_balls hδ
  let _ := hfin.fintype
  let I := Option (ι × S)
  refine ⟨Fintype.card I,by positivity,?_⟩
  intro n hn y
  let E := OpenGlue.warmFeatureCrop (n:=n) p L d e
  let E' := E∩positiveStaticSet n
  have hE : MeasurableSet E := OpenGlue.warmFeatureCrop_meas p L d e
  have hE' : MeasurableSet E' := hE.inter (positiveStaticSet_meas n)
  let F : I → Set (Paths n)
    | none => {w | n*δ≤total (Thermo.loss L k) w}
    | some i => (E'∩Lap.bin L δ n (Y i.1))∩{w | |pathR L p w-i.2.val|≤δ}
  have hF (i : I) : MeasurableSet (F i) := by
    cases i with
    | none => exact measurableSet_le measurable_const (total_B (site_B L (err_joint k)) n).meas
    | some i =>
      exact (hE'.inter (bin_meas _ _ _ _)).inter
        (measurableSet_le ((pathR_meas _ _).sub_const _).norm measurable_const)
  have hP (w : Paths n) (hw : w∈E') (t : ℝ) : 0≤empSign w t :=
    crop_sign_of_support hn p hd hw.2 hw.1 t
  have hD (w : Paths n) (hw : w∈E') : pathR L p w ∈ Icc 0 L := by
    refine ⟨pathR_nonneg p w (hP w hw),(le_abs_self _).trans ((pathR_abs L p w).trans_eq ?_)⟩
    change (UnfrozenUpper.clockMeasure L).real univ = L
    exact UnfrozenUpper.clock_length hL.le
  have hCover : ∀ w∈E',∃ i : I,w∈F i := by
    intro w hw
    rcases le_total (n*δ) (total (Thermo.loss L k) w) with ha|ha
    · exact ⟨none,ha⟩
    obtain ⟨i,hi⟩ := hY L n w ha
    obtain ⟨x,hx,hx'⟩ := Set.mem_iUnion₂.mp (hcov (hD w hw))
    have hc : |pathR L p w-x|≤δ := (Real.dist_eq _ _ ▸ Metric.mem_ball.mp hx').le
    exact ⟨some (i,⟨x,hx⟩),⟨⟨hw,hi⟩,hc⟩⟩
  have hW : ∀ i : I, Integrable (fun g : Couplings n p=>(normSector L Γ g (F i) y)^θ) (disorder n p) ∧
      (∫ g,(normSector L Γ g (F i) y)^θ ∂disorder n p) ≤ Real.exp ((n:ℝ)*θ*(b+ε)) := by
    rintro (_|i)
    · obtain ⟨hi,hu⟩ := norm_tail_frac hn hL.le hΓ hθ hθ' y (hk n)
      have hnn : 0≤(n:ℝ)*θ := mul_nonneg (Nat.cast_nonneg n) hθ.le
      exact ⟨hi,hu.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) hnn))⟩
    let r := i.2.val+δ
    have hI := hS i.2.property
    have hr : 0≤r := by
      have hh := hI.1
      unfold r
      linarith
    have hbnd : r≤L+δ := by unfold r; linarith [hI.2]
    have hRB (w : Paths n) (hw : w∈F (some i)) :
        r-2*δ≤pathR L p w ∧ pathR L p w≤r := by
      have hh : |pathR L p w-i.2.val|≤δ := hw.2
      have h := abs_le.mp hh
      unfold r
      constructor <;> linarith
    obtain ⟨hi,hu⟩ := warm_entropy_cell (b:=Y i.1) hn hp hL hΓ hθ hθ' hd hδ.le hr hgap
      (hF (some i)) (fun _ hw=>hw.1.1.1) (fun _ hw=>hw.1.2)
      (fun w hw=>hP w hw.1.1) hRB y
    simp_rw [normSector_is_cell]
    refine ⟨hi,hu.trans (Real.exp_le_exp.mpr ?_)⟩
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg n) hθ.le)
    change b+modulusE L p δ + r*δ≤b+ε
    linarith [mul_le_mul_of_nonneg_right hbnd hδ.le]
  have hsum := rpow_cover (m:=disorder n p) (ι:=I) hθ hθ'
    (normSector_meas hL.le hΓ E' y) (fun g=>normSector_nn g E' y)
    (fun i g=>normSector_nn g (F i) y) (fun g=>trace_cover hL.le hΓ hE' F hF hCover y g)
    (fun i=>(hW i).1) (fun i=>(hW i).2)
  simpa only [E',drop_positive_static hL hΓ hE] using hsum

#print axioms sector_finite_bound
end Paper3.FrozenFraction

