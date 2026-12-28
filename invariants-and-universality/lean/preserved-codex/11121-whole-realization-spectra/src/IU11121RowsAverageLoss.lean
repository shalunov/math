import IU11121RowsTallyPermutation
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

variable {a₀ b₀ c₀ : V.obj → Iℕ V}

theorem average_loss (fj : FiniteSet V J) (flip : FlipPair V J d)
    (sub : V.sub B J) {m w h : Iℕ V}
    (bad : m * number V B ≤ number V J)
    (old : Tally V J a₀ α) (new : Tally V J b₀ β)
    (bound : ∀ j, V.mem j J → a₀ j * w ≤ h)
    (pair : ∀ j, V.mem j J → ¬V.mem j B →
      2 * (m * (a₀ j * w)) ≤ b₀ j + b₀ (V.app d j) + 4*h) :
    m * (α*w) ≤ β + number V J * (4*h) := by
  obtain ⟨c,tc,onB,offB⟩ := tally_exception (fin_sub fj sub) sub (2*(m*h))
  have l := tally_scale old (2*m*w)
  have r := tally_add (tally_add (tally_add new (tally_flip new flip)) (tally_const fj (4*h))) tc
  have le : α * (2*m*w) ≤ β + β + number V J * (4*h) + number V B * (2*(m*h)) := by
    apply tally_le l r
    intro j mj
    rw [show a₀ j * (2*m*w) = 2*(m*(a₀ j*w)) by ring]
    by_cases mb : V.mem j B
    · rw [onB _ mb]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bound _ mj)
        (ProductSpace.N.nonneg m)) (two_positive V).le).trans
          (le_add_of_nonneg_left (ProductSpace.N.nonneg _))
    rw [offB _ mb,add_zero]
    exact pair j mj mb
  apply cancel_pos_left _ (two_positive V)
  calc
    _ = α * (2*m*w) := by ring
    _ ≤ _ := le
    _ = β + β + number V J * (4*h) + (m*number V B)*(2*h) := by ring
    _ ≤ β + β + number V J * (4*h) + number V J*(2*h) :=
      add_le_add_right (mul_le_mul_of_nonneg_right bad (ProductSpace.N.nonneg _)) _
    _ ≤ _ := (le_add_of_nonneg_right (ProductSpace.N.nonneg (number V J*(2*h)))).trans_eq (by ring)

theorem row_loss {f w a n s t e x : Iℕ V}
    (localW : f*x ≤ s*w) (cap : n*w ≤ f)
    (sum : s*(γ*a) ≤ t+n*(γ*e)) :
    γ * (x * (f*a)) ≤ t*w+γ*(f*e) := by
  calc
    _ = (f*x)*(γ*a) := by ring
    _ ≤ (s*w)*(γ*a) := mul_le_mul_of_nonneg_right localW (ProductSpace.N.nonneg _)
    _ = s*(γ*a)*w := by ring
    _ ≤ (t+n*(γ*e))*w := mul_le_mul_of_nonneg_right sum (ProductSpace.N.nonneg _)
    _ = t*w + (n*w)*(γ*e) := by ring
    _ ≤ t*w + f*(γ*e) := add_le_add_right (mul_le_mul_of_nonneg_right cap (ProductSpace.N.nonneg _)) _
    _ = _ := by ring

theorem average_step {k f w a x e t u y : Iℕ V}
    (row : y*(x*(f*a)) ≤ t*w+y*(f*e))
    (col : maskFactor k * (t*w) ≤ u+y*(4*(f*β))) :
    y * (x * (maskFactor k * (f*a))) ≤ u + y*nextError k f β e := by
  calc
    _ = maskFactor k * (y*(x*(f*a))) := by ring
    _ ≤ maskFactor k * (t*w+y*(f*e)) :=
      mul_le_mul_of_nonneg_left row (ProductSpace.N.nonneg _)
    _ = maskFactor k * (t*w)+maskFactor k*(y*(f*e)) := by ring
    _ ≤ (u+y*(4*(f*β))) + maskFactor k*(y*(f*e)) := add_le_add_left col _
    _ = _ := by unfold nextError; ring

end
end IU11121.Spectra.FreshRows
