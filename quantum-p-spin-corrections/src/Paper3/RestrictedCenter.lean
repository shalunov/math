module

public import Verified4
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
open Thermo
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {β Γ : ℝ} {g : (n : ℕ) → Ω → Couplings n p}

def restricted (n p : ℕ) (β Γ : ℝ) (A : Set (Paths n)) :=
  (∫ y, Real.log (piece β Γ y A) ∂disorder n p)/n

theorem restriction_bound (ν : Measure (Paths n)) [IsFiniteMeasure ν]
    (hn : 0 < n) (p : ℕ) (hβ : 0 ≤ β) :
    High.centered (logTrace (p:=p) ν β) β := by
  by_cases he : ν = 0
  · subst ν
    intro s
    have hu : 1 ≤ Real.exp (n*s^2*β^2/2) := Real.one_le_exp_iff.mpr (by positivity)
    simpa [logTrace,pathTrace] using hu
  have hm : 0 < ν.real Set.univ := ENNReal.toReal_pos
    (fun h => he (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _)
  exact restricted_mgf _ hm hn p hβ

theorem restrict_center (hβ : 0 < β) (hΓ : 0 ≤ Γ)
    (hg : ∀ n, MeasurePreserving (g n) μ (disorder n p))
    (A : (n : ℕ) → Set (Paths n)) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ =>
      Real.log (piece β Γ (g n x) (A n))/n - restricted n p β Γ (A n))
      atTop (𝓝 0) := by
  have := bare_fin hβ.le hΓ
  let ν n := (Interp.law (bare β Γ) n).restrict (A n)
  let F (n : ℕ) := logTrace (p:=p) (ν n) β
  let X (n : ℕ) (x : Ω) := F n (g n x) - ∫ y, F n y ∂disorder n p
  have hb : Bound μ β X := by
    intro n hn s
    let G (y : Couplings n p) := Real.exp (s*(F n y - ∫ z, F n z ∂disorder n p))
    obtain ⟨hi,hu⟩ := restriction_bound (ν n) hn p hβ.le s
    have hm : Measurable G :=
      (measurable_const.mul ((logTrace_meas _ _ _).sub measurable_const)).exp
    refine ⟨(hg n).integrable_comp_of_integrable (g:=G) hi,?_⟩
    have he := integral_map (μ:=μ) (hg n).measurable.aemeasurable hm.aestronglyMeasurable
    rw [(hg n).map_eq] at he
    exact he.symm.trans_le hu
  have hh := self_average hβ hb
  simp only [X,sub_div] at hh
  exact hh
end Paper3.Cut
