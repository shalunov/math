module

public import UnfrozenTrialEntropy
public import UnfrozenCalendarCandidate
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace Paper3.UnfrozenLower
open UnfrozenTwoFlip

abbrev Clocks := ℕ × (ℕ → ℝ)

def flipInitial (w : Loop) : Loop := (!w.1,w.2)
def phase (u : Clocks) (t : ℝ) : Bool := value (false,u) t

theorem value_phase (b : Bool) (u : Clocks) (t : ℝ) :
    value (b,u) t = xor b (phase u t) := by
  simp [phase,value]

theorem value_flipInitial (w : Loop) (t : ℝ) :
    value (flipInitial w) t = !value w t := by
  rcases w with ⟨b,u⟩
  change value (!b,u) t = !value (b,u) t
  rw [value_phase, value_phase]
  cases b <;> cases phase u t <;> rfl

theorem h_flipInitial (L : ℝ) (w : Loop) : h L (flipInitial w) = h L w := by
  unfold h minority away
  simp_rw [value_flipInitial]
  have step (t : ℝ) :
      ((!value w t) = (flipInitial w).1) ↔ value w t = w.1 := by
    change ((!value w t) = !w.1) ↔ _
    cases value w t <;> cases w.1 <;> decide
  simp_rw [step]

theorem density_clock_invariant (p L G : ℝ) (w : Loop) :
    dens p L G (flipInitial w) = dens p L G w := by
  simp only [dens,weight,h_flipInitial]
  rfl

def fairInit : Measure Bool :=
  ENNReal.ofReal (1/2 : ℝ) • (Measure.dirac false + Measure.dirac true)

def clocksSector (L G : ℝ) (k : ℕ) : Measure Clocks :=
  ENNReal.ofReal (G^(2*k) / (Nat.factorial (2*k):ℝ)) •
    (cube L k).map (fun u => (encode k false u).2)

def bareClocks (L G : ℝ) : Measure Clocks := Measure.sum (clocksSector L G)

theorem fairInit_isProbability : IsProbabilityMeasure fairInit := by
  constructor
  have h2 : (Measure.dirac false + Measure.dirac true) univ = ENNReal.ofReal ((1:ℝ)+1) := by
    rw [Measure.add_apply, measure_univ,measure_univ,ENNReal.ofReal_add zero_le_one zero_le_one,
      ENNReal.ofReal_one]
  rw [fairInit,Measure.smul_apply,smul_eq_mul,h2,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

instance : IsProbabilityMeasure fairInit := fairInit_isProbability

theorem clocksSector_finite {L G : ℝ} (hL : 0 ≤ L) (k : ℕ) :
    IsFiniteMeasure (clocksSector L G k) := by
  have : IsFiniteMeasure (cube L k) := ⟨by rw [cube_mass hL]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ((cube L k).map (fun u => (encode k false u).2)) :=
    (cube L k).isFiniteMeasure_map _
  unfold clocksSector
  constructor
  rw [Measure.smul_apply]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem bareClocks_sFinite {L G : ℝ} (hL : 0 ≤ L) : SFinite (bareClocks L G) := by
  have (k : ℕ) : IsFiniteMeasure (clocksSector L G k) := clocksSector_finite hL k
  unfold bareClocks
  infer_instance

/-- Direct factorization of the encoded initial sign and clocks; no majority orientation. -/
theorem bare_initial_factor {L G : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G) :
    bare L G = fairInit.prod (bareClocks L G) := by
  have (k : ℕ) : IsFiniteMeasure (cube L k) := ⟨by rw [cube_mass hL]; exact ENNReal.ofReal_lt_top⟩
  have (k : ℕ) : IsFiniteMeasure ((cube L k).map (fun u => (encode k false u).2)) :=
    (cube L k).isFiniteMeasure_map _
  have (k : ℕ) : IsFiniteMeasure (clocksSector L G k) := clocksSector_finite hL k
  rw [bareClocks,Measure.prod_sum_right]
  unfold bare
  apply congrArg Measure.sum
  funext k
  unfold clocksSector fairInit
  rw [Measure.prod_smul_right, Measure.prod_smul_left, Measure.add_prod,
    Measure.dirac_prod, Measure.dirac_prod]
  rw [Measure.map_map measurable_prodMk_left (encode_meas _ _).snd,
    Measure.map_map measurable_prodMk_left (encode_meas _ _).snd]
  have hf (b : Bool) : (Prod.mk b ∘ fun u => (encode k false u).2) = encode k b := rfl
  rw [hf false, hf true, smul_smul, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

def trialClockLaw (p L G : ℝ) : Measure Clocks :=
  (bareClocks L G).withDensity (fun u => ENNReal.ofReal (dens p L G (false,u)))

def actualTrialLaw (p L G : ℝ) : Measure Loop :=
  (bare L G).withDensity (fun w => ENNReal.ofReal (dens p L G w))

theorem density_initial_irrelevant (p L G : ℝ) (w : Loop) :
    dens p L G w = dens p L G (false,w.2) := by
  rcases w with ⟨b,u⟩
  cases b
  · rfl
  · exact (density_clock_invariant p L G (true,u)).symm

theorem trial_law_probability {p L G : ℝ} (hp : 0 < p) (hL : 0 < L) (hG : 0 ≤ G) :
    IsProbabilityMeasure (actualTrialLaw p L G) := by
  constructor
  unfold actualTrialLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_dens hp hL.le hG)
      (.of_forall fun w => (dens_bounds (G:=G) hp hL.le w).1),
    dens_integral hp hL hG, ENNReal.ofReal_one]

/-- Exact clock-conditioned fair orientation for the restricted normalized physical trial. -/
theorem trial_law_factors {p L G : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G) :
    actualTrialLaw p L G = fairInit.prod (trialClockLaw p L G) := by
  have := bareClocks_sFinite (G:=G) hL
  unfold actualTrialLaw trialClockLaw
  rw [bare_initial_factor hL hG]
  have hm : Measurable (fun u : Clocks => ENNReal.ofReal (dens p L G (false,u))) :=
    ((dens_meas p L G).comp measurable_prodMk_left).ennreal_ofReal
  rw [prod_withDensity_right hm]
  apply congrArg (fun f => (fairInit.prod (bareClocks L G)).withDensity f)
  funext w
  rw [density_initial_irrelevant p L G w]

theorem trial_clock_probability {p L G : ℝ} (hp : 0 < p) (hL : 0 < L) (hG : 0 ≤ G) :
    IsProbabilityMeasure (trialClockLaw p L G) := by
  have := bareClocks_sFinite (G:=G) hL.le
  have : SFinite (trialClockLaw p L G) := by unfold trialClockLaw; infer_instance
  have hh := (trial_law_probability hp hL hG).measure_univ
  rw [trial_law_factors hL.le hG, ← Set.univ_prod_univ,Measure.prod_prod,measure_univ,one_mul] at hh
  exact ⟨hh⟩

/-- The same factorization holds for the actual iid product of n physical loops. -/
theorem trial_vector_factors {p L G : ℝ} (hp : 0 < p) (hL : 0 < L) (hG : 0 ≤ G) (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow Bool Clocks (Fin n))
      (Measure.pi (fun _ : Fin n => actualTrialLaw p L G))
      ((Measure.pi (fun _ : Fin n => fairInit)).prod
        (Measure.pi (fun _ : Fin n => trialClockLaw p L G))) := by
  have := trial_clock_probability hp hL hG
  simp_rw [trial_law_factors hL.le hG]
  exact measurePreserving_arrowProdEquivProdArrow Bool Clocks (Fin n) _ _

#print axioms value_flipInitial
#print axioms density_clock_invariant
#print axioms bare_initial_factor
#print axioms trial_law_probability
#print axioms trial_law_factors
#print axioms trial_vector_factors
end Paper3.UnfrozenLower
