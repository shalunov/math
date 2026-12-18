module

public import MomentSharp
public import Paper3.ClassicalSector

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Paper3.UnfrozenUpper

def logEntropy {X : Type*} [MeasurableSpace X] (m : Measure X) (f : X → ℝ) : ℝ :=
  ∫ x, f x * Real.log (f x) ∂m

/-- Gibbs entropy inequality against an unnormalized reference.
    The zero-density case is handled without logarithm of a ratio. -/
theorem gibbs_integrand {y r z : ℝ} (hy : 0≤y) (hz : 0<z) :
    y ≤ y*Real.log y + y*r + Real.log z*y + Real.exp (-r)/z := by
  by_cases hzero : y=0
  · simp [hzero,div_nonneg (Real.exp_nonneg _) hz.le]
  have hpy : 0<y := lt_of_le_of_ne hy (Ne.symm hzero)
  let g := Real.exp (-r)/z
  have hg : 0<g := div_pos (Real.exp_pos _) hz
  have hh := Real.log_le_sub_one_of_pos (div_pos hg hpy)
  rw [Real.log_div hg.ne' hpy.ne'] at hh
  have hlog : Real.log g = -r-Real.log z := by
    dsimp [g]; rw [Real.log_div (Real.exp_pos _).ne' hz.ne', Real.log_exp]
  rw [hlog] at hh
  have hm := mul_le_mul_of_nonneg_left hh hy
  rw [mul_sub y (g/y) 1,mul_div_cancel₀ _ hpy.ne', mul_one] at hm
  dsimp [g] at hm
  nlinarith

theorem finite_gibbs {X : Type*} [MeasurableSpace X] {m : Measure X} {f R : X → ℝ}
    (hf0 : ∀ᵐ x ∂m, 0≤f x) (hf : Integrable f m) (hf1 : (∫ x, f x ∂m)=1)
    (hfd : Integrable (fun x => f x*Real.log (f x)) m)
    (hfr : Integrable (fun x => f x*R x) m)
    (hg : Integrable (fun x => Real.exp (-R x)) m)
    (hz : 0 < ∫ x, Real.exp (-R x) ∂m) :
    -logEntropy m f - (∫ x, f x*R x ∂m) ≤ Real.log (∫ x, Real.exp (-R x) ∂m) := by
  let Z := ∫ x, Real.exp (-R x) ∂m
  have h := integral_mono_ae hf
    (((hfd.add hfr).add (hf.const_mul (Real.log Z))).add (hg.div_const Z))
    (hf0.mono fun x hx => gibbs_integrand hx hz)
  rw [integral_add' ((hfd.add hfr).add (hf.const_mul (Real.log Z))) (hg.div_const Z),
    integral_add' (hfd.add hfr) (hf.const_mul (Real.log Z)),
    integral_add' hfd hfr] at h
  change (∫ x,f x ∂m) ≤
    logEntropy m f + (∫ x,f x*R x ∂m) + (∫ x,Real.log Z*f x ∂m) +
      (∫ x,Real.exp (-R x)/Z ∂m) at h
  rw [integral_const_mul,integral_div,hf1,mul_one] at h
  change 1 ≤ logEntropy m f + (∫ x,f x*R x ∂m) + Real.log Z + Z/Z at h
  rw [div_self hz.ne'] at h
  linarith

def activeLoop (ω : Paper3.Loop) : ℝ := if ω.2.1=0 then 0 else 1

theorem activeLoop_meas : Measurable activeLoop :=
  (measurable_of_countable (fun n : ℕ => if n=0 then (0:ℝ) else 1)).comp measurable_snd.fst

theorem activeLoop_nonneg (ω : Paper3.Loop) : 0≤activeLoop ω := by unfold activeLoop; split <;> positivity

theorem activeLoop_le (ω : Paper3.Loop) : activeLoop ω≤1 := by unfold activeLoop; split <;> norm_num

def staticLoops : Set Paper3.Loop := {ω | ω.2.1=0}

theorem staticLoops_meas : MeasurableSet staticLoops :=
  (measurableSet_singleton 0).preimage measurable_snd.fst

theorem staticLoops_mass {L Γ : ℝ} (hL : 0≤L) :
    Paper3.bare L Γ staticLoops=1 := by
  let S := Paper3.initialSector false ∪ Paper3.initialSector true
  have hS : staticLoops=S := by
    ext ω
    constructor
    · intro hw
      have h0 : ω.2.1=0 := hw
      rcases h : ω.1
      · exact Or.inl ⟨h0,h⟩
      · exact Or.inr ⟨h0,h⟩
    · intro hw
      exact hw.elim (fun h=>h.1) (fun h=>h.1)
  rw [hS,show S=Paper3.initialSector false ∪ Paper3.initialSector true from rfl,
    measure_union _ (Paper3.initialSector_meas true),Paper3.initialSector_mass hL,Paper3.initialSector_mass hL,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  · norm_num
  · exact Set.disjoint_left.mpr fun _ h h' => Bool.false_ne_true (h.2.symm.trans h'.2)

theorem active_weight_mass {L Γ T : ℝ} (hL : 0≤L) (hΓ : 0≤Γ) :
    (∫ ω, Real.exp (-T*activeLoop ω) ∂Paper3.bare L Γ) =
      1+(Real.cosh (L*Γ)-1)*Real.exp (-T) := by
  let m := Paper3.bare L Γ
  haveI : IsFiniteMeasure m := ⟨by dsimp [m]; rw [Paper3.bare_mass hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  have hstatic : m.real staticLoops = 1 := by simp [m,Measure.real,staticLoops_mass hL]
  have hact : m.real staticLoopsᶜ = Real.cosh (L*Γ)-1 := by
    rw [measureReal_compl staticLoops_meas,hstatic]
    simp [m,Measure.real,Paper3.bare_mass hL hΓ,ENNReal.toReal_ofReal (Real.cosh_pos _).le]
  have heq : (fun ω => Real.exp (-T*activeLoop ω)) =
      staticLoops.indicator (fun _ => (1:ℝ)) + staticLoopsᶜ.indicator (fun _ => Real.exp (-T)) := by
    funext ω
    by_cases hw : ω.2.1=0 <;> simp [activeLoop, staticLoops,Set.indicator,hw]
  rw [heq,integral_add' ((integrable_const _).indicator staticLoops_meas)
    ((integrable_const _).indicator staticLoops_meas.compl),
    integral_indicator_const (1:ℝ) staticLoops_meas,integral_indicator_const _ staticLoops_meas.compl,
    smul_eq_mul,mul_one,smul_eq_mul,hstatic,hact]

theorem active_entropy_bound {L Γ T : ℝ} (hL : 0≤L) (hΓ : 0≤Γ) (hT : 0≤T)
    {f : Paper3.Loop → ℝ} (hf0 : ∀ᵐ ω ∂Paper3.bare L Γ, 0≤f ω)
    (hf : Integrable f (Paper3.bare L Γ)) (hf1 : (∫ ω,f ω ∂Paper3.bare L Γ)=1)
    (hfd : Integrable (fun ω=>f ω*Real.log (f ω)) (Paper3.bare L Γ)) :
    -logEntropy (Paper3.bare L Γ) f ≤
      Real.log (1+(Real.cosh (L*Γ)-1)*Real.exp (-T)) +
        T * (∫ ω,f ω*activeLoop ω ∂Paper3.bare L Γ) := by
  let m := Paper3.bare L Γ
  haveI : IsFiniteMeasure m := ⟨by dsimp [m]; rw [Paper3.bare_mass hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  have ha : Integrable (fun ω => f ω*activeLoop ω) m := by
    have hh : ∀ᵐ ω ∂m, ‖activeLoop ω‖≤(1:ℝ) := Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (activeLoop_nonneg ω)]; exact activeLoop_le _
    simpa only [mul_comm] using hf.bdd_mul activeLoop_meas.aestronglyMeasurable hh
  have hr : Integrable (fun ω => f ω*(T*activeLoop ω)) m := by
    simpa [mul_comm,mul_left_comm,mul_assoc] using ha.const_mul T
  have hi : Integrable (fun ω => Real.exp (-(T*activeLoop ω))) m := by
    apply Integrable.of_bound (C:=1) (measurable_const.mul activeLoop_meas).neg.exp.aestronglyMeasurable
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hT (activeLoop_nonneg _))
  have hmass : (∫ ω, Real.exp (-(T*activeLoop ω)) ∂m) =
     1+(Real.cosh (L*Γ)-1)*Real.exp (-T) := by simpa [m,neg_mul] using active_weight_mass hL hΓ (T:=T)
  have hz : 0 < ∫ ω, Real.exp (-(T*activeLoop ω)) ∂m := by
    rw [hmass]
    have h := sub_nonneg.mpr (Real.one_le_cosh (L*Γ))
    nlinarith [mul_nonneg h (Real.exp_nonneg (-T))]
  have hh := finite_gibbs hf0 hf hf1 hfd hr hi hz
  rw [hmass] at hh
  have hrw : (∫ ω,f ω*(T*activeLoop ω) ∂m) = T*(∫ ω,f ω*activeLoop ω ∂m) := by
    rw [← integral_const_mul]
    congr 1
    funext ω
    ring
  change -logEntropy m f - _ ≤ _ at hh
  rw [hrw] at hh
  linarith

end Paper3.UnfrozenUpper
