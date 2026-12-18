module

public import Paper3.Corrected
@[expose] public section

noncomputable section
open Finset MeasureTheory
namespace Paper3
variable {n r t p : ℕ}
def subspins (i : Fin r → Fin n) (x : Spin n) : Spin r := fun j => x (i j)
def subpaths (i : Fin r → Fin n) (ω : Paths n) : Paths r := fun j => ω (i j)

theorem visit_sum (L : ℝ) (ω : Paths n) (f : Spin n → ℝ) :
    ∑ x, occupation L ω x * f x = ∫ t in Set.Icc (0:ℝ) L, f (state ω t) := by
  unfold occupation
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun x _ => (occupation_integrable L ω x).mul_const (f x))]
  simp [ite_mul]

theorem visit_project (L : ℝ) (ω : Paths n) (i : Fin r → Fin n) (f : Spin r → ℝ) :
    ∑ x, occupation L (subpaths i ω) x * f x =
      ∑ x, occupation L ω x * f (subspins i x) := by
  rw [visit_sum,visit_sum _ _ (fun x => f (subspins i x))]
  rfl

def covTerm (p : ℕ) (x y : Spin n) := (n:ℝ)/2 * overlap x y ^ p
theorem cov_sum (p : ℕ) (L : ℝ) (ω τ : Paths n) :
    actionCov p L ω τ =
      ∑ x, occupation L ω x * ∑ y, occupation L τ y * covTerm p x y := by
  rw [cov_overlap]
  simp only [mul_sum,covTerm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem cov_project (p : ℕ) (L : ℝ) (ω τ : Paths n) (i : Fin r → Fin n) :
    actionCov p L (subpaths i ω) (subpaths i τ) = ∑ x, occupation L ω x *
      ∑ y, occupation L τ y * covTerm p (subspins i x) (subspins i y) := by
  rw [cov_sum,visit_project L ω i (fun x => ∑ y, occupation L (subpaths i τ) y * covTerm p x y)]
  apply sum_congr rfl
  intro x _
  rw [visit_project L τ i (covTerm p (subspins i x))]

theorem covTerm_split (hr : 0 < r) (ht : 0 < t) (hp : Even p) (x y : Spin (r+t)) :
    covTerm p x y ≤
      covTerm p (subspins (Fin.castAdd t) x) (subspins (Fin.castAdd t) y) +
      covTerm p (subspins (Fin.natAdd r) x) (subspins (Fin.natAdd r) y) := by
  let a := overlap (subspins (Fin.castAdd t) x) (subspins (Fin.castAdd t) y)
  let b := overlap (subspins (Fin.natAdd r) x) (subspins (Fin.natAdd r) y)
  let N : ℝ := r + (t:ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hv : (r:ℝ)/N + t/N = 1 := by rw [← add_div]; exact div_self hN.ne'
  have he : overlap x y = (r:ℝ)/N * a + t/N*b := by
    unfold a b overlap
    rw [Fin.sum_univ_add,Nat.cast_add]
    unfold spin subspins
    dsimp only [N]
    field_simp
  have hc := (hp.convexOn_pow (𝕜:=ℝ)).2 (Set.mem_univ a) (Set.mem_univ b)
    (show 0 ≤ (r:ℝ)/N by positivity) (show 0 ≤ (t:ℝ)/N by positivity) hv
  simp only [smul_eq_mul] at hc
  unfold covTerm
  rw [he,Nat.cast_add]
  refine (mul_le_mul_of_nonneg_left hc (show 0 ≤ N/2 by positivity)).trans_eq ?_
  change N/2 * ((r:ℝ)/N * a^p + (t:ℝ)/N * b^p) = (r:ℝ)/2 * a^p + (t:ℝ)/2 * b^p
  field_simp

theorem covariance_split (hr : 0 < r) (ht : 0 < t) (hp : Even p) (L : ℝ)
    (ω τ : Paths (r+t)) :
    actionCov p L ω τ ≤
      actionCov p L (subpaths (Fin.castAdd t) ω) (subpaths (Fin.castAdd t) τ) +
      actionCov p L (subpaths (Fin.natAdd r) ω) (subpaths (Fin.natAdd r) τ) := by
  rw [cov_sum,cov_project,cov_project,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_add,← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (occupation_nonneg _ _ _)
  apply sum_le_sum
  intro y _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (covTerm_split hr ht hp x y) (occupation_nonneg _ _ _)
end Paper3
