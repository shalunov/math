module
public import SKDSearch

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {U : Set P}

omit [MeasurableSpace P] in
theorem pay_cap (U : Set P) {B : ℝ} (e : 0 ≤ B) (b : ∀ p, |f p| ≤ B) (z : ℕ → P) :
    |firstPay U f z| ≤ B := by
  unfold firstPay
  split
  · exact b _
  simpa using e

theorem pay_tame (u : MeasurableSet U) (t : Tame f) : Tame (firstPay U f) := by
  obtain ⟨m,B,b⟩ := t
  have e : Measurable (fun z : ℕ → P => seek fun k => z k ∈ U) :=
    seek_meas (fun k => measurable_pi_apply k u)
  have a : MeasurableSet {z : ℕ → P | ∃ k, z k ∈ U} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun k => measurable_pi_apply k u
  exact ⟨Measurable.ite a (m.comp (variable_eval e (fun k => measurable_pi_apply k))) measurable_const,
    |B|,pay_cap _ (abs_nonneg _) (fun p => (b p).trans (le_abs_self _))⟩

theorem pay_integral (μ : Measure P) [IsProbabilityMeasure μ]
    (u : MeasurableSet U) (t : Tame f) :
    μ.real U * (∫ z, firstPay U f z ∂iidStream μ) = ∫ p in U, f p ∂μ := by
  let L := iidStream μ
  let H := firstPay U f
  let K := fun z : P × (ℕ → P) => if z.1 ∈ U then f z.1 else H z.2
  have v := pay_tame u t
  have k : Tame K := by
    obtain ⟨a,A,g⟩ := t
    obtain ⟨b,B,h⟩ := v
    refine ⟨Measurable.ite (measurable_fst u) (a.comp measurable_fst)
      (b.comp measurable_snd),max A B,fun z => ?_⟩
    unfold K
    split
    · exact (g _).trans (le_max_left ..)
    exact (h _).trans (le_max_right ..)
  have e : (∫ z, H z ∂L) = ∫ z, K z ∂μ.prod L := by
    rw [← head_tail_law μ,integral_map (lane_meas ..).aemeasurable k.1.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall (pay_step U f))
  rw [integral_prod _ (tame_int k)] at e
  have q (p : P) : (∫ z, K (p,z) ∂L) =
      U.indicator f p + Uᶜ.indicator (fun _ => ∫ z, H z ∂L) p := by
    by_cases a : p ∈ U <;> simp [K,a]
  simp_rw [q] at e
  rw [integral_add ((tame_int t).indicator u) ((integrable_const _).indicator u.compl),
    integral_indicator u,integral_indicator u.compl,setIntegral_const,smul_eq_mul,
    probReal_compl_eq_one_sub u] at e
  change μ.real U * (∫ z, H z ∂L) = _
  linarith only [e]

-- REPORTS
end SK
end
end
#check SK.pay_cap
#print axioms SK.pay_cap
#check SK.pay_tame
#print axioms SK.pay_tame
#check SK.pay_integral
#print axioms SK.pay_integral
