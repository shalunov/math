module
public import SKRealAxis

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}

open Complex
def rayPoly (Γ β x : ℝ) (n : ℕ) (h d : ℝ) (N : ℕ) :=
  ∑ k ∈ range N, tayCoeff x k * rayJet Γ β n h d k

theorem poly_compare (Γ β : ℝ) (n : ℕ) (h d : ℝ) (N : ℕ) {R x : ℝ} (hx : |x| ≤ R) :
    ‖rayPoly Γ β x n h d N - rayPoly Γ β x n 0 d N‖ ≤ polyDiff Γ β n h d R N := by
  unfold rayPoly polyDiff
  rw [←sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun k _ => ?_))
  rw [←mul_sub,norm_mul,tayCoeff,norm_div,norm_pow,norm_mul,norm_I,one_mul,norm_real,
    Real.norm_eq_abs,norm_natCast]
  gcongr

theorem factorial_double (N : ℕ) :
    (↑(2*N).factorial:ℝ) ≤ 4^N * (N.factorial:ℝ)^2 := by
  suffices (2*N).factorial ≤ 4^N * N.factorial^2 by exact_mod_cast this
  rw [two_mul,← Nat.add_choose_mul_factorial_mul_factorial N N,sq,←mul_assoc]
  have e : 2^(N+N) = 4^N := by rw [←two_mul,pow_mul];rfl
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans_eq e))

def rate (Γ β : ℝ) := 12 * (1+gevreyC Γ β 2) * β

theorem rate_pos (Γ : ℝ) {β : ℝ} (hb : 0 < β) : 0 < rate Γ β := by
  have := gevrey_nn Γ β 2
  unfold rate;positivity

theorem budget_le (Γ β x : ℝ) (N : ℕ) {u : ℝ} (hu : 0 ≤ u) (he : u ≤ β) :
    budget (3*scaleK Γ β N) x N u ≤ 3 * (rate Γ β * |x| * N)^N := by
  have h := gevrey_nn Γ β 2
  have hp := hu.trans he
  have hn : 0 < (N.factorial:ℝ) := by positivity
  calc
    _ ≤ 3*((1+gevreyC Γ β 2)^N * (4^N*(N.factorial:ℝ)^2))*(3*|x| *β)^N/N.factorial := by
      unfold budget scaleK
      gcongr
      exact factorial_double N
    _ = 3*(rate Γ β * |x|)^N * N.factorial := by
      unfold rate
      rw [show 12*(1+gevreyC Γ β 2)*β*|x| = (1+gevreyC Γ β 2)*4*(3*|x| *β) by ring]
      simp only [mul_pow]
      field_simp
    _ ≤ _ := by
      rw [mul_pow (rate Γ β * |x|),←mul_assoc]
      unfold rate
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le_pow N) (by positivity)

variable {Γ β h d : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β) (hh : 0 ≤ h) (hd : 0 ≤ d)
  (he : h+d ≤ β)
include hg hb hh hd he

theorem ray_remainder {N : ℕ} (hn : admissible Γ β N n) (x : ℝ) :
    ‖rayVal Γ β x n h d - rayPoly Γ β x n h d N‖ ≤ 3 * (rate Γ β * |x| * N)^N := by
  refine le_trans ?_ (budget_le Γ β x N (add_nonneg hh hd) he)
  unfold rayVal rayPoly rayJet
  split_ifs with ht
  · exact boundC hg hb hn x true N h d (h+d) hh ht.le (by linarith) 0 (by omega)
  exact boundC hg hb hn x false N d h (h+d) hd (le_of_not_gt ht) (by linarith) 0 (by omega)

theorem diameter_bound {N : ℕ} (hn : admissible Γ β N n) {R x : ℝ} (hx : |x| ≤ R) :
    ‖Dn n Γ β h d x‖ ≤ 3 * (rate Γ β * |x| * N)^N + polyDiff Γ β n h d R N := by
  rw [real_D Γ x n hb hh hd,norm_div,Complex.norm_ofNat]
  have a := ray_remainder hg hb hh hd he hn x
  have b := ray_remainder hg hb le_rfl hd (by linarith) hn x
  have c := poly_compare Γ β n h d N hx
  have j := (norm_sub_le (rayVal Γ β x n h d - rayPoly Γ β x n h d N)
    (rayVal Γ β x n 0 d - rayPoly Γ β x n 0 d N)).trans (add_le_add a b)
  have k := (norm_add_le _ _).trans (add_le_add j c)
  rw [show (rayVal Γ β x n h d - rayPoly Γ β x n h d N) -
      (rayVal Γ β x n 0 d - rayPoly Γ β x n 0 d N) +
      (rayPoly Γ β x n h d N - rayPoly Γ β x n 0 d N) =
      rayVal Γ β x n h d - rayVal Γ β x n 0 d by ring] at k
  linarith [norm_nonneg (rayPoly Γ β x n h d N - rayPoly Γ β x n 0 d N)]

-- REPORTS
end SK
end
end
#check SK.poly_compare
#print axioms SK.poly_compare
#check SK.factorial_double
#print axioms SK.factorial_double
#check SK.rate_pos
#print axioms SK.rate_pos
#check SK.budget_le
#print axioms SK.budget_le
#check SK.ray_remainder
#print axioms SK.ray_remainder
#check SK.diameter_bound
#print axioms SK.diameter_bound
