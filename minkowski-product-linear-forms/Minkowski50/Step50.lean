module

public import Minkowski50.Plans
public import Minkowski50.Cover

@[expose] public section

open Matrix
namespace Inhomogeneous
open Cert
noncomputable section
variable {n : ℕ}

def dual (A : Mat n) : Mat n := (A⁻¹)ᵀ

def short (A : Mat n) : ℝ :=
  sInf {r | ∃ z : Vec n, ZVec z ∧ z ≠ 0 ∧ squared (A *ᵥ z) = r}

def stableCases : Cases := fun d c u e =>
  ∃ A : Mat d, Stable A ∧ c = short (dual A) ∧ u = d - 12*M A ∧ (e ↔ Cubic A)

theorem moments50 (g : Geometry stableCases) (hH : Hermite stableCases)
    (hf : Smooth stableCases) (ha : SlabBound) (hb : TailBound)
    (d : ℕ) (hd : 0 < d) (hd' : d ≤ 50) : StableMom d := by
  have s := spectral_of_plan spectralCertificate hH hf ha hb
  have h := moment_bound50 g s hd hd'
  intro A hA hm
  exact (h _ _ (Cubic A) ⟨A,hA,rfl,rfl,Iff.rfl⟩).2 (by linarith)

/-- Conditional checkpoint. All 49 recurrence tables and rational constants are proofs,
not hypotheses. Remaining inputs are the geometric and Fourier statements below. -/
theorem product50_of_kernel_certificate
    (ho : ∀ n, 1 ≤ n → n ≤ 50 → OrbitStability n)
    (g : Geometry stableCases) (hH : Hermite stableCases)
    (hf : Smooth stableCases) (ha : SlabBound) (hb : TailBound) :
    ∀ (n : ℕ), 1 ≤ n → n ≤ 50 → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det ≠ 0 →
    ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ |A.det| / 2 ^ n :=
  product50_of_moments ho (moments50 g hH hf ha hb)

end
end Inhomogeneous
