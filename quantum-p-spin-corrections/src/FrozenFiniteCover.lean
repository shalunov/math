module

public import FrozenFractionalCell
public import FrozenSectorSplit

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped Classical ENNReal Topology
namespace Paper3.FrozenFraction
open Paper3.FrozenShort Paper3.Lap Paper3.Interp Paper3.Thermo Paper3.Cut

theorem rpow_sum {ι : Type*} (s : Finset ι) (u : ι → ℝ) (hu : ∀ i∈s,0≤u i)
    {θ : ℝ} (hθ : 0<θ) (hθ' : θ≤1) :
    (∑ i∈s,u i)^θ ≤ ∑ i∈s,(u i)^θ := by
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hθ.ne']
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (hu i (mem_insert_self i s))
      (Finset.sum_nonneg (fun j hj=>hu j (mem_insert_of_mem hj))) hθ.le hθ').trans
      (add_le_add_right (ih (fun j hj=>hu j (mem_insert_of_mem hj))) _)

/-- A measurable positive Z satisfying this fractional bound has the
    normalized expected log bound. No zero-log convention is used. -/
theorem log_from_fraction {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} [IsProbabilityMeasure m]
    {Z : Ω→ℝ} {θ B : ℝ} (hθ : 0<θ) (hB : 0<B) (hZ : ∀ g,0<Z g)
    (hlog : Integrable (fun g => Real.log (Z g)) m)
    (hi : Integrable (fun g=>Z g^θ) m) (hm : (∫ g,Z g^θ ∂m)≤B) :
    (∫ g, Real.log (Z g) ∂m)≤Real.log B/θ := by
  have hp (g : Ω) : θ*Real.log (Z g)-Real.log B ≤ Z g^θ/B-1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos (hZ g) θ) hB)
    rwa [Real.log_div (Real.rpow_pos_of_pos (hZ g) _).ne' hB.ne',Real.log_rpow (hZ g)] at h
  have hh := integral_mono ((hlog.const_mul θ).sub (integrable_const (Real.log B)))
    ((hi.div_const B).sub (integrable_const 1)) hp
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (hlog.const_mul _) (integrable_const _),
    integral_sub (hi.div_const _) (integrable_const _),integral_const_mul,integral_div,
    integral_const,integral_const,probReal_univ,one_smul,one_smul] at hh
  exact (le_div_iff₀ hθ).2 (by linarith [(div_le_one hB).2 hm])

variable {n p : ℕ} {L Γ θ : ℝ}

theorem warm_trace_int_shape (hL : 0≤L) (hΓ : 0≤Γ) (y : Spin n) (g : Couplings n p) :
    Integrable (fun w => Real.exp (action L g (turns y w))) (law (shapeProb L Γ) n) := by
  have := shape_probability hL hΓ
  have ht : Measurable (turns y : Paths n → Paths n) :=
    turns_joint_meas.comp (measurable_const.prodMk measurable_id)
  apply Integrable.of_bound ((measurable_action g L).exp.comp ht).aestronglyMeasurable
    (Real.exp (‖U g‖*L))
  exact ae_of_all _ (fun w=>by
    change ‖Real.exp (action L g (turns y w))‖≤_
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    exact (le_abs_self _).trans (action_bound g _ hL))

def normSector (L Γ : ℝ) (g : Couplings n p) (E : Set (Paths n)) (y : Spin n) :=
  ∫ w in E, Real.exp (action L g (turns y w)) ∂law (shapeProb L Γ) n

theorem normSector_nn (g : Couplings n p) (E : Set (Paths n)) (y : Spin n) :
    0≤normSector L Γ g E y := integral_nonneg (fun _=>(Real.exp_pos _).le)

theorem normSector_mono (hL : 0≤L) (hΓ : 0≤Γ) (y : Spin n) (g : Couplings n p)
    {E F : Set (Paths n)} (h : E ⊆ F) (_hF : MeasurableSet F) :
    normSector L Γ g E y ≤ normSector L Γ g F y :=
  setIntegral_mono_set (warm_trace_int_shape hL hΓ y g).integrableOn
    (ae_of_all _ (fun _=>(Real.exp_pos _).le)) (ae_of_all _ h)

theorem normalize_sector (hL : 0≤L) (hΓ : 0≤Γ) (g : Couplings n p)
    (E : Set (Paths n)) (y : Spin n) :
    warmSector L Γ g E y = ((shapeLaw L Γ).real univ)^n * normSector L Γ g E y := by
  have hM : 0<(shapeLaw L Γ).real univ := by rw [shape_mass hL hΓ]; exact Real.cosh_pos _
  have := shape_finite hL hΓ
  unfold normSector warmSector shapeProb
  rw [unit_pi hM,Measure.restrict_smul,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (inv_nonneg.mpr hM.le),inv_pow,← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hM.ne'),one_mul]

theorem trace_cover {ι : Type} [Fintype ι] (hL : 0≤L) (hΓ : 0≤Γ)
    {E : Set (Paths n)} (he : MeasurableSet E) (F : ι → Set (Paths n))
    (hf : ∀ i,MeasurableSet (F i)) (hc : ∀ w∈E,∃ i,w∈F i)
    (y : Spin n) (g : Couplings n p) :
    normSector L Γ g E y ≤ ∑ i,normSector L Γ g (F i) y := by
  let H w := Real.exp (action L g (turns y w))
  have hi := warm_trace_int_shape hL hΓ y g
  let G (i : ι) := (F i).indicator H
  have hh (i : ι) (_ : i∈(Finset.univ : Finset ι)) : Integrable (G i) (law (shapeProb L Γ) n) := hi.indicator (hf i)
  rw [normSector,← integral_indicator he]
  refine (integral_mono (hi.indicator he) (integrable_finsetSum univ hh) ?_).trans ?_
  · intro w
    have hg (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) : 0≤G i w :=
      Set.indicator_nonneg (fun _ _=>(Real.exp_pos _).le) _
    by_cases hw : w∈E
    · obtain ⟨i,hi'⟩ := hc w hw
      rw [Set.indicator_of_mem hw]
      simpa only [G,H,Set.indicator_of_mem hi'] using single_le_sum hg (mem_univ i)
    rw [Set.indicator_of_notMem hw]
    exact sum_nonneg hg
  rw [integral_finsetSum _ hh]
  exact sum_le_sum (fun i _=>by unfold G normSector; rw [integral_indicator (hf i)])

theorem rpow_cover {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {m : Measure Ω}
    {θ : ℝ} (hθ : 0<θ) (hθ' : θ≤1)
    {Z : Ω→ℝ} (hZ : Measurable Z) (hZ₀ : ∀ g,0≤Z g)
    {F : ι→Ω→ℝ} (hF₀ : ∀ i g,0≤F i g) (hc : ∀ g,Z g≤∑ i,F i g)
    (hF : ∀ i,Integrable (fun g=>F i g^θ) m) {b : ℝ}
    (hb : ∀ i,(∫ g,F i g^θ ∂m)≤b) :
    Integrable (fun g=>Z g^θ) m ∧ (∫ g,Z g^θ ∂m)≤(Fintype.card ι:ℝ)*b := by
  have hle (g : Ω) : Z g^θ≤∑ i,(F i g)^θ :=
    (Real.rpow_le_rpow (hZ₀ g) (hc g) hθ.le).trans
      (rpow_sum univ (fun i=>F i g) (fun i _=>hF₀ i g) hθ hθ')
  have hi := integrable_finsetSum univ (fun i _=>hF i)
  have hzg : Integrable (fun g=>Z g^θ) m := hi.mono
    ((Real.continuous_rpow_const hθ.le).measurable.comp hZ).aestronglyMeasurable
    (ae_of_all _ (fun g => by
      change ‖Z g^θ‖≤‖∑ i,(F i g)^θ‖
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hZ₀ g) _)]
      exact (hle g).trans (le_abs_self _)))
  refine ⟨hzg,(integral_mono hzg hi hle).trans ?_⟩
  rw [integral_finsetSum _ (fun i _=>hF i)]
  exact (sum_le_sum (fun i _=>hb i)).trans_eq (by simp)

#print axioms log_from_fraction
#print axioms trace_cover
#print axioms rpow_cover
end Paper3.FrozenFraction

