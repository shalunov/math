module
public import WeightedWeierstrassCoeffs16
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Rank
@[expose] public section
noncomputable section
open Set Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
def hankel (p:ℕ→ℂ)(k:ℕ) : Matrix (Fin k) (Fin k) ℂ:=fun i j=>p (i.val+j.val)
def powers {m:ℕ}(x:Fin m→ℂ)(k:ℕ):Matrix (Fin m) (Fin k) ℂ:=fun u j=>x u^j.val
theorem hankel_factor {m k:ℕ}(x d:Fin m→ℂ):
    hankel (fun a=>∑u,d u*x u^a) k = (powers x k).transpose * diagonal d * powers x k:=by
  ext i j;rw [Matrix.mul_apply];simp only [hankel,Matrix.mul_diagonal,powers,Matrix.transpose_apply,pow_add]
  apply Finset.sum_congr rfl;intro u _;ring
theorem hankel_exact {m:ℕ}(x d:Fin m→ℂ)(xi:Function.Injective x)(nz:∀u,d u≠0):
    (hankel (fun a=>∑u,d u*x u^a) m).det≠0:=by
  rw [hankel_factor]
  change ((vandermonde x).transpose * (diagonal d) * vandermonde x).det≠0
  simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal]
  have n:=Matrix.det_vandermonde_ne_zero_iff.mpr xi
  exact mul_ne_zero (mul_ne_zero n (Finset.prod_ne_zero_iff.mpr (fun u _=>nz u))) n
theorem hankel_over {m k:ℕ}(x d:Fin m→ℂ)(big:m<k):
    (hankel (fun a=>∑u,d u*x u^a) k).det=0:=by
  rw [hankel_factor]
  by_contra non
  have eq:=Matrix.rank_of_det_ne_zero non
  have le:=Matrix.rank_mul_le_left ((powers x k).transpose *diagonal d) (powers x k)
  have bd:=Matrix.rank_le_card_width ((powers x k).transpose * diagonal d)
  rw [eq] at le
  simp only [Fintype.card_fin] at le bd
  omega
end EAC.ResultI.Weighted15.Divisor16
end
