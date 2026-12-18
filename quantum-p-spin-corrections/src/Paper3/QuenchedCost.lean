module

public import Paper3.RestrictedCenter
public import Mathlib.Probability.Kernel.Representation
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
variable {β Γ : ℝ}
attribute [local instance] PiCountable.metricSpace

theorem coupling (p : ℕ) :
    ∃ g : (n : ℕ) → Set.Icc (0:ℝ) 1 → Couplings n p,
      ∀ n, MeasurePreserving (g n) volume (disorder n p) := by
  choose g hm he using fun n => (disorder n p).exists_measurable_map_eq
  exact ⟨g,fun n => ⟨hm n,he n⟩⟩

def SamePressure (β Γ : ℝ) (p : ℕ) (A : (n : ℕ) → Set (Paths n)) :=
  Tendsto (fun n => restricted n p β Γ (A n) - pressure n p β Γ) atTop (𝓝 0)

theorem Kept.expected (hβ : 0 < β) (hΓ : 0 ≤ Γ)
    {A : (n : ℕ) → Set (Paths n)} (h : Kept β Γ p (fun n => (A n)ᶜ)) :
    SamePressure β Γ p A := by
  obtain ⟨g,hg⟩ := coupling p
  obtain ⟨_,_,hk⟩ := h
  obtain ⟨z,⟨_,hs⟩,hr,hq⟩ := ((hk hg).and
    ((restrict_center hβ hΓ hg A).and (quenched_centering hβ hΓ hg))).exists
  simp only [compl_compl,sample] at hs
  have hh := (hs.add hq).sub hr
  rw [zero_add,sub_zero] at hh
  apply hh.congr
  intro n
  ring

theorem classical_pressure (hβ : 0 < β) (hΓ : 0 ≤ Γ) (h : free β Γ < rem β) :
    ∃ b, Shrinks b ∧ ∀ᶠ p in atTop,
      SamePressure β Γ p (fun n => (mobile n (b p))ᶜ) ∧
      Kept β Γ p (fun n => mobile n (b p)) ∧
      ∀ n, 0 < n → 1 ≤ (bareN n β Γ).real (mobile n (b p))ᶜ := by
  obtain ⟨b,hb,hk⟩ := classical_sector hβ hΓ h
  refine ⟨b,hb,?_⟩
  filter_upwards [hk] with p hp
  refine ⟨Kept.expected hβ hΓ ?_,hp⟩
  simpa only [compl_compl] using hp.1

theorem quantum_pressure (hβ : 0 < β) (hΓ : 0 ≤ Γ) (h : rem β < free β Γ) :
    ∃ b, Shrinks b ∧ ∀ᶠ p in atTop,
      SamePressure β Γ p (blBall (bare β Γ) code (b p)) ∧
      Kept β Γ p (fun n => (blBall (bare β Γ) code (b p) n)ᶜ) ∧
      Tendsto (fun n => (bareN n β Γ).real (blBall (bare β Γ) code (b p) n) /
        (Real.cosh (β*Γ))^n) atTop (𝓝 1) := by
  obtain ⟨b,hb,hk⟩ := quantum_loops hβ hΓ h
  refine ⟨b,hb,?_⟩
  filter_upwards [hk] with p hp
  exact ⟨Kept.expected hβ hΓ hp.1,hp⟩
end Paper3.Cut
