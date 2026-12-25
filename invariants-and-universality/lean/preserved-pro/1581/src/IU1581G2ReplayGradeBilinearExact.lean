import IU1581G2ReplayGradeGenerationExact
import Mathlib.Algebra.DirectSum.Module

section
set_option autoImplicit false

open scoped DirectSum

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

variable (G : Type u) [Group G]

abbrev IntegralGradePiece (m : ℕ) := Additive (lowerGrade G m)
abbrev IntegralLowerGraded := ⨁ m : ℕ, IntegralGradePiece G m

def gradePieceBracket (m n : ℕ) (x : IntegralGradePiece G m) :
    IntegralGradePiece G n →ₗ[ℤ] IntegralGradePiece G (m+n+1) :=
  ((bracketRightHom G m n (Additive.toMul x)).toAdditive).toIntLinearMap

theorem gradePieceBracket_apply (m n : ℕ) (x : IntegralGradePiece G m)
    (y : IntegralGradePiece G n) :
    gradePieceBracket G m n x y =
      Additive.ofMul (actualGradeBracket G m n (Additive.toMul x) (Additive.toMul y)) := rfl

def gradeBracketFrom (m : ℕ) (x : IntegralGradePiece G m) :
    IntegralLowerGraded G →ₗ[ℤ] IntegralLowerGraded G :=
  DirectSum.toModule ℤ ℕ (IntegralLowerGraded G) (fun n =>
    (DirectSum.lof ℤ ℕ (IntegralGradePiece G) (m+n+1)).comp (gradePieceBracket G m n x))

theorem gradeBracketFrom_lof (m n : ℕ) (x : IntegralGradePiece G m) (y : IntegralGradePiece G n) :
    gradeBracketFrom G m x (DirectSum.lof ℤ ℕ (IntegralGradePiece G) n y) =
      DirectSum.lof ℤ ℕ (IntegralGradePiece G) (m+n+1) (gradePieceBracket G m n x y) := by
  exact DirectSum.toModule_lof ℤ n y

def gradeBracketLeftLinear (m : ℕ) :
    IntegralGradePiece G m →ₗ[ℤ] IntegralLowerGraded G →ₗ[ℤ] IntegralLowerGraded G :=
  ({ toFun := gradeBracketFrom G m
     map_zero' := by
       apply DirectSum.linearMap_ext
       intro n
       apply LinearMap.ext
       intro y
       simp only [LinearMap.comp_apply,gradeBracketFrom_lof,LinearMap.zero_apply]
       change DirectSum.lof ℤ ℕ (IntegralGradePiece G) (m+n+1)
         (Additive.ofMul (actualGradeBracket G m n 1 (Additive.toMul y))) = 0
       have h := map_one (bracketLeftHom G m n (Additive.toMul y))
       change actualGradeBracket G m n 1 (Additive.toMul y) = 1 at h
       rw [h]
       exact map_zero _
     map_add' := by
       intro x y
       apply DirectSum.linearMap_ext
       intro n
       apply LinearMap.ext
       intro z
       simp only [LinearMap.comp_apply,LinearMap.add_apply,gradeBracketFrom_lof]
       rw [← map_add]
       apply congrArg (DirectSum.lof ℤ ℕ (IntegralGradePiece G) (m+n+1))
       exact congrArg Additive.ofMul
         (actualGradeBracket_mul_left G m n (Additive.toMul x) (Additive.toMul y) (Additive.toMul z)) }
      : IntegralGradePiece G m →+ IntegralLowerGraded G →ₗ[ℤ] IntegralLowerGraded G).toIntLinearMap

/-- Actual bilinear extension of the positive lower-central bracket to the integral direct sum.
The alternating and Lie identities are separate homogeneous checks; no Lie ring is assumed. -/
def gradedBilinear :
    IntegralLowerGraded G →ₗ[ℤ] IntegralLowerGraded G →ₗ[ℤ] IntegralLowerGraded G :=
  DirectSum.toModule ℤ ℕ (IntegralLowerGraded G →ₗ[ℤ] IntegralLowerGraded G)
    (gradeBracketLeftLinear G)

theorem gradedBilinear_lof (m n : ℕ) (x : IntegralGradePiece G m) (y : IntegralGradePiece G n) :
    gradedBilinear G (DirectSum.lof ℤ ℕ (IntegralGradePiece G) m x)
      (DirectSum.lof ℤ ℕ (IntegralGradePiece G) n y) =
    DirectSum.lof ℤ ℕ (IntegralGradePiece G) (m+n+1) (gradePieceBracket G m n x y) := by
  rw [gradedBilinear,DirectSum.toModule_lof]
  exact gradeBracketFrom_lof G m n x y

theorem gradedBilinear_of (m n : ℕ) (x : IntegralGradePiece G m) (y : IntegralGradePiece G n) :
    gradedBilinear G (DirectSum.of (IntegralGradePiece G) m x)
      (DirectSum.of (IntegralGradePiece G) n y) =
    DirectSum.of (IntegralGradePiece G) (m+n+1) (gradePieceBracket G m n x y) :=
  gradedBilinear_lof G m n x y


end InvariantsUniversality.LastLayer1581
end
end

#print axioms InvariantsUniversality.LastLayer1581.gradedBilinear_lof
#print axioms InvariantsUniversality.LastLayer1581.gradedBilinear_of
