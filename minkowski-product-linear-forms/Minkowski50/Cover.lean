module

public import Minkowski50.Torus

@[expose] public section

open Finset Matrix MeasureTheory
namespace Inhomogeneous
noncomputable section
variable {n : ℕ}

lemma sq_par (A : Mat n) (x y : Vec n) :
    squared (A *ᵥ (x-y)) + squared (A *ᵥ (x+y)) =
    2 * squared (A *ᵥ x) + 2 * squared (A *ᵥ y) := by
  simp only [squared, mulVec_add, mulVec_sub, Pi.add_apply, Pi.sub_apply, Finset.mul_sum,
    ← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

lemma qpar (A : Mat n) (x y : Vec n) :
    q A y + q A (x+x-y) ≤ 2*q A x + 2*q A (x-y) := by
  have h : (q A y+q A (x+x-y))/2 - q A x ≤ q A (x-y) := by
    apply le_q
    intro v hv
    have h' : (q A y+q A (x+x-y))/2 - squared (A *ᵥ (x-y-v)) ≤ q A x := by
      apply le_q
      intro z hz
      have hp := sq_par A (x-z) (x-y-v)
      rw [show x-z-(x-y-v)=y-(z-v) by abel,
          show x-z+(x-y-v)=x+x-y-(z+v) by abel] at hp
      linarith [q_le A y (hz.sub hv), q_le A (x+x-y) (hz.add hv)]
    linarith
  linarith

lemma Qpar (A : Mat n) (x y : Tor n) :
    Q A y + Q A (x+x-y) ≤ 2*Q A x + 2*Q A (x-y) := by
  obtain ⟨x,rfl⟩ := quotient_circle.surjective x
  obtain ⟨y,rfl⟩ := quotient_circle.surjective y
  simp only [← circle_add, ← circle_sub, Q_circle]
  exact qpar A x y

lemma integral_double {f : Tor n → ℝ} (hf : Continuous f) :
    (∫ x, f (x+x) ∂μ n) = ∫ x, f x ∂μ n := by
  have hm := Measure.measurePreserving_zsmul (μ n) (by decide : (2:ℤ) ≠ 0)
  have hi := integral_map (μ:=μ n) hm.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hm.map_eq] at hi
  simpa [two_zsmul] using hi.symm

lemma tor_integrable {f : Tor n → ℝ} (hf : Continuous f) : Integrable f (μ n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma Q_le_three_M (A : Mat n) (y : Tor n) : Q A y ≤ 3 * M A := by
  have hs : Continuous (fun x : Tor n => Q A (x-y)) :=
    (cont_Q A).comp (continuous_id.sub continuous_const)
  have hsd : Continuous (fun x : Tor n => Q A (x+x-y)) :=
    hs.comp (continuous_id.add continuous_id)
  have h₁ : Integrable (fun _ : Tor n => Q A y) (μ n) := integrable_const _
  have h₂ := tor_integrable hsd
  have h₃ := (Q_integrable A).const_mul (2:ℝ)
  have h₄ := (tor_integrable hs).const_mul (2:ℝ)
  have hi := integral_mono (h₁.add h₂) (h₃.add h₄) (fun x => Qpar A x y)
  simp only [Pi.add_apply, integral_add h₁ h₂, integral_add h₃ h₄, integral_const_mul,
    integral_double hs, integral_sub_right_eq_self (Q A) y, integral_const,
    probReal_univ, one_smul] at hi
  unfold M
  linarith

def StableMom (n : ℕ) : Prop :=
  ∀ A : Mat n, Stable A → (n:ℝ)/12 ≤ M A → Cubic A

lemma stableCover_of_stableMom (h : StableMom n) : StableCover n := by
  intro A hA b hb
  have hd : A.det ≠ 0 := fun he => by simpa [he] using hA.1
  have hm : (n:ℝ)/4 ≤ q A (A⁻¹ *ᵥ b) := by
    apply le_q
    intro z hz
    rw [mulVec_sub, mulVec_mulVec, mul_nonsing_inv _ (IsUnit.mk0 _ hd), one_mulVec]
    exact hb _ hz
  have hs := Q_le_three_M A (circle (A⁻¹ *ᵥ b))
  rw [Q_circle] at hs
  exact h A hA (by linarith)

theorem product50_of_moments (ho : ∀ n, 1 ≤ n → n ≤ 50 → OrbitStability n)
    (hc : ∀ n, 1 ≤ n → n ≤ 50 → StableMom n) :
    ∀ (n : ℕ), 1 ≤ n → n ≤ 50 → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det ≠ 0 →
    ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ |A.det| / 2 ^ n :=
  product50_of_geometric_inputs ho (fun n hn hn' => stableCover_of_stableMom (hc n hn hn'))

end
end Inhomogeneous
