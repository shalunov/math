module

public import Paper3.BLBall
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
open Interp Thermo
variable {μ : Measure Loop} [IsFiniteMeasure μ] {δ : ℝ}
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {φ : Loop → X}
variable {β Γ : ℝ}

theorem typical_ball (hm : 0 < μ.real Set.univ) (hφ : Measurable φ) (hδ : 0 < δ) :
    Tendsto (fun n => (law μ n).real (blBall μ φ δ n)/(μ.real Set.univ)^n) atTop (𝓝 1) := by
  obtain ⟨I,hI,hf⟩ := free_tail hm hφ hδ
  have hh : Tendsto (fun n => (law μ n).real (blBall μ φ δ n)ᶜ/(μ.real Set.univ)^n)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (decay hI)
    · exact Eventually.of_forall fun _ => div_nonneg measureReal_nonneg (by positivity)
    filter_upwards [hf] with n hn
    apply (div_le_iff₀ (pow_pos hm _)).2
    rw [mul_sub,sub_eq_add_neg,Real.exp_add,Real.exp_nat_mul,Real.exp_log hm,mul_comm] at hn
    exact hn
  have he := hh.const_sub 1
  rw [sub_zero] at he
  apply he.congr
  intro n
  rw [measureReal_compl (bl_meas _ hφ _ _),law_mass,sub_div,div_self (pow_pos hm _).ne',
    sub_sub_cancel]

theorem quantum_sector (hβ : 0 < β) (hΓ : 0 ≤ Γ) (h : rem β < free β Γ)
    (hφ : Measurable φ) :
    ∃ b, Shrinks b ∧ ∀ᶠ p in atTop,
      Kept β Γ p (fun n => (blBall (bare β Γ) φ (b p) n)ᶜ) ∧
      Tendsto (fun n => (bareN n β Γ).real (blBall (bare β Γ) φ (b p) n) /
        (Real.cosh (β*Γ))^n) atTop (𝓝 1) := by
  have := bare_fin hβ.le hΓ
  have hm := bare_pos hβ.le hΓ
  apply diagonal (P:=fun p b => Kept β Γ p (fun n => (blBall (bare β Γ) φ b n)ᶜ) ∧
      Tendsto (fun n => (bareN n β Γ).real (blBall (bare β Γ) φ b n) /
        (Real.cosh (β*Γ))^n) atTop (𝓝 1))
  intro b hb
  obtain ⟨I,hI,hf⟩ := free_tail hm hφ hb
  rw [bare_real hβ.le hΓ] at hf
  filter_upwards [transfer hβ hΓ h hI (E:=fun n => (blBall (bare β Γ) φ b n)ᶜ)
    (fun n => (bl_meas _ hφ b n).compl) hf] with p hp
  have hl := typical_ball hm hφ hb
  rw [bare_real hβ.le hΓ] at hl
  exact ⟨hp,hl⟩
end Paper3.Cut
