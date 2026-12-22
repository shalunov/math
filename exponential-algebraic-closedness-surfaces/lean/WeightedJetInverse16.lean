module
public import WeightedFactoredJets16
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section
open Set Matrix AddMonoidAlgebra Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
variable {ι J K:Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Field K] {b:ℕ}

theorem lower_of_invertible_jet {N:ℕ}(A:Matrix (Fin N) (Fin N) ℂ)(nz:A.det≠0)
    (v:Fin N→ℂ)(T:Matrix (Fin N) (Fin N) ℂ)(u:Fin N→ℂ)(eq:v ᵥ* A=u ᵥ* T)
    {K C η:ℝ}(cp:0≤C)(kp:0≤K)(ep:0≤η)
    (inv:∀i j,‖A⁻¹ i j‖≤K)(vel:∀i j,‖T i j‖≤C)
    (large:∃i:Fin N,(N:ℝ)^2*η*C*K<‖v i‖):∃j,η<‖u j‖:=by
  classical
  by_contra! no
  obtain ⟨i,hi⟩:=large
  have ha:(u ᵥ* T) ᵥ* A⁻¹=v:=by rw [←eq,Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nz),Matrix.vecMul_one]
  have mid (j:Fin N):‖(u ᵥ* T) j‖≤N*(η*C):=by
    change ‖∑k,u k*T k j‖≤_
    calc _ ≤ ∑k,‖u k*T k j‖:=norm_sum_le _ _
         _ ≤ ∑_:Fin N,η*C:=by apply sum_le_sum;intro k _;rw [norm_mul];exact mul_le_mul (no k) (vel k j) (norm_nonneg _) ep
         _ = _:=by simp
  apply hi.not_ge;rw [←ha]
  change ‖∑j,(u ᵥ* T) j*A⁻¹ j i‖≤_
  calc _ ≤ ∑j,‖(u ᵥ* T) j*A⁻¹ j i‖:=norm_sum_le _ _
       _ ≤ ∑_:Fin N,(N*(η*C))*K:=by apply sum_le_sum;intro j _;rw [norm_mul];exact mul_le_mul (mid j) (inv j i) (norm_nonneg _) (by positivity)
       _ = _:=by simp;ring
end EAC.ResultI.Weighted15.Wronskian16
end
