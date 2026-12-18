module

public import FrozenScalarBin
public import FrozenSectorEnergy
public import FrozenFractionalCell

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped Classical ENNReal Topology
namespace Paper3.FrozenFraction
open Paper3.FrozenShort Paper3.Lap Paper3.Interp Paper3.Thermo
variable {n p k : ℕ} {L Γ d e e' θ δ r : ℝ}

theorem R_turns_match (p : ℕ) (L : ℝ) (y : Spin n) (w : Paths n) :
    overlapTime p L y (Lap.turns y w) = pathR L p w := by
  rw [overlapTime_turns_eq]
  unfold sourceR pathR empSign total
  simp_rw [empiricalLoop_integral w (sourceSign_meas _)]
  rfl

theorem cov_turns_same (p : ℕ) (L : ℝ) (y : Spin n) (w : Paths n) :
    actionCov p L (Lap.turns y w) (Lap.turns y w)/2 = actionCov p L w w/2 := by
  rw [cov_integral,cov_integral,turns_q]

def cellMeasure (L Γ : ℝ) (E : Set (Paths n)) (y : Spin n) : Measure (Paths n) :=
  ((law (shapeProb L Γ) n).restrict E).map (Lap.turns y)

theorem turns_meas (y : Spin n) : Measurable (Lap.turns y : Paths n → Paths n) :=
  turns_joint_meas.comp (measurable_const.prodMk measurable_id)
instance [IsProbabilityMeasure (shapeProb L Γ)] (E : Set (Paths n)) (y : Spin n) :
    IsFiniteMeasure (cellMeasure L Γ E y) := by unfold cellMeasure; infer_instance

theorem cell_mass (E : Set (Paths n)) (y : Spin n) :
    (cellMeasure L Γ E y).real univ=(law (shapeProb L Γ) n).real E := by
  unfold Measure.real cellMeasure
  rw [Measure.map_apply (turns_meas y) MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply MeasurableSet.univ,univ_inter]

theorem cell_ae {E : Set (Paths n)} (he : MeasurableSet E) (y : Spin n)
    {f : Paths n → Prop} (hf : MeasurableSet {w | f w}) (h : ∀ w∈E, f (Lap.turns y w)) :
    ∀ᵐ w ∂cellMeasure L Γ E y, f w := by
  rw [cellMeasure,ae_map_iff (turns_meas y).aemeasurable hf]
  exact (ae_restrict_mem he).mono h

theorem cell_trace (E : Set (Paths n)) (y : Spin n) (g : Couplings n p) :
    pathTrace (cellMeasure L Γ E y) L g =
      ∫ w in E, Real.exp (action L g (Lap.turns y w)) ∂law (shapeProb L Γ) n := by
  unfold pathTrace cellMeasure
  exact integral_map (turns_meas y).aemeasurable (measurable_action g L).exp.aestronglyMeasurable

theorem overlapTime_meas (p : ℕ) (L : ℝ) (y : Spin n) :
    Measurable (overlapTime p L y) := by
  have h : Measurable (fun z : Paths n × ℝ => overlap (state z.1 z.2) y ^p) :=
    (measurable_of_countable (fun x : Spin n=>overlap x y ^p)).comp measurable_state
  exact h.stronglyMeasurable.integral_prod_right'.measurable

def normalizedScore (L Γ : ℝ) (p : ℕ) (θ d e : ℝ) :=
  θ*L^2/4+sSup (frozenValues L Γ p θ d e)-Real.log ((shapeLaw L Γ).real univ)

theorem warm_entropy_cell {E : Set (Paths n)} {b : Thermo.Mesh k → ℝ}
    (hn : 0<n) (hp : 0<p) (hL : 0<L) (hΓ : 0≤Γ) (hθ : 0<θ) (hθ' : θ≤1)
    (hd : d≤1/2) (hδ : 0≤δ) (hr : 0≤r)
    (hgap : 4*modulusE L p δ≤L^2*(e'-e)) (hE : MeasurableSet E)
    (hcrop : E ⊆ OpenGlue.warmFeatureCrop p L d e)
    (hbin : E ⊆ Lap.bin L δ n b)
    (hpos : ∀ w∈E,∀ t,0≤empSign w t)
    (hR : ∀ w∈E, r-2*δ≤pathR L p w ∧ pathR L p w≤r)
    (y : Spin n) :
    Integrable (fun g => (pathTrace (p:=p) (cellMeasure L Γ E y) L g)^θ) (disorder n p) ∧
    (∫ g, (pathTrace (cellMeasure L Γ E y) L g)^θ ∂disorder n p) ≤
      Real.exp ((n:ℝ)*θ*(normalizedScore L Γ p θ d e'+modulusE L p δ + r*δ)) := by
  have := shape_probability hL.le hΓ
  let m := cellMeasure L Γ E y
  have hC : m.real univ=(law (shapeProb L Γ) n).real E := cell_mass E y
  rcases (measureReal_nonneg (μ:=m) (s:=univ)).eq_or_lt with hz|hz
  · have hm0 : m = 0 := Measure.measure_univ_eq_zero.mp
      ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz.symm)
    change Integrable (fun g=> (pathTrace (p:=p) m L g)^θ) _ ∧
      (∫ g, (pathTrace m L g)^θ ∂disorder n p) ≤ _
    rw [hm0]
    simpa [pathTrace,Real.zero_rpow hθ.ne'] using (Real.exp_pos _).le
  obtain ⟨h,a⟩ := conditional hn hE (hC ▸ hz)
  let ν := changeLaw (shapeProb L Γ) h
  have : IsProbabilityMeasure ν := a.den.prob
  have hN : (0:ℝ)<n := by positivity
  have ha : (∫ w,moving w ∂ν)≤d := a.bound moving_B (fun w hw=>by
    have hh := ((crop_sample_constraints hn p hL hd w).mp (hcrop hw)).1
    rw [empiricalLoop_integral w moving_B.meas] at hh
    exact (div_le_iff₀' hN).mp hh)
  have hδw (w : Paths n) (hw : w∈E) :
      |energyP p L (empiricalLoop w)-energyP p L ν|≤modulusE L p δ := by
    have hu := a.in_bin hbin p w hw
    have hv := cEnergy_turns_eq p L y w
    rw [cov_turns_same] at hv
    rw [hv,← mul_sub,abs_mul,abs_of_pos hN] at hu
    exact le_of_mul_le_mul_left hu hN
  obtain ⟨w₀,hw₀⟩ : E.Nonempty := by
    by_contra hno
    have hh : E=∅ := Set.not_nonempty_iff_eq_empty.mp hno
    have hm := a.pos
    simp [hh] at hm
  have hen : L^2-4*energyP p L ν≤L^2*e' := by
    have hbar := ((crop_sample_constraints hn p hL hd w₀).mp (hcrop hw₀)).2
    linarith [(abs_le.mp (hδw w₀ hw₀)).2]
  have hS := shape_value_le_physical hL hΓ hθ' hd p a.den ha hen
  let A := energyP p L ν
  let R := sourceR L p ν
  let v := entropy (shapeProb L Γ) h
  have hR₀ : 0≤R := sourceR_nonneg a hpos p
  have hRr : R≤r := cond_sourceR_le a hpos hp r (fun w hw=>(hR w hw).2)
  let Q := A-(1-θ)*R^2/4+modulusE L p δ+r*δ
  have hscore : Q-v ≤ normalizedScore L Γ p θ d e'+modulusE L p δ+r*δ := by
    unfold Q A R v normalizedScore
    linarith
  have hstep : ∀ᵐ w ∂m,
      fracPath p L θ y w+(1-θ)*(overlapTime p L y w-r)^2/4≤Q := by
    apply cell_ae hE
    · have hx := overlapTime_meas p L y
      unfold fracPath
      exact measurableSet_le ((((diagonal_meas n p L).div_const 2 |>.div_const n).sub
        ((hx.pow_const 2).const_mul (1-θ) |>.div_const 4)).add
        (((hx.sub_const r).pow_const 2).const_mul (1-θ) |>.div_const 4)) measurable_const
    · intro w hw
      rw [fracPath,cEnergy_turns_eq,R_turns_match,mul_div_cancel_left₀ _ hN.ne']
      have hcost : R^2 - 2*r*pathR L p w+r^2 ≤ 4*r*δ := by
        have hab := mul_le_mul hRr hRr hR₀ hr
        have hc := mul_le_mul_of_nonneg_left (hR w hw).1 (show 0≤2*r by positivity)
        nlinarith
      have hh := mul_le_mul_of_nonneg_left hcost (sub_nonneg.mpr hθ')
      have h₀ := mul_nonneg hδ hr
      have h₁ := mul_le_mul_of_nonneg_right (show 1-θ≤1 by linarith) h₀
      unfold Q A
      nlinarith [(abs_le.mp (hδw w hw)).2]
  have hm : m.real univ≤Real.exp (-(n*v)) := by rw [hC]; exact a.cost
  obtain ⟨hi,hu⟩ := fractional_cell hn hL.le hθ hθ' y m r Q _ (Real.exp_pos _) hm hstep
  refine ⟨hi,hu.trans ?_⟩
  rw [← Real.exp_mul,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hscore (mul_nonneg hN.le hθ.le)]

#print axioms warm_entropy_cell
end Paper3.FrozenFraction

