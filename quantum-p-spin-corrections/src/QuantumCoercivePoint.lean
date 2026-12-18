module

public import QuantumScoreKernel
public import QuantumPower
public import QuantumLocal
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace FiniteOrderHelper.QuantumScore

/-- First-order source estimate with a single explicit boundary-layer term.
Multiplying by the Eq. (7) time L¹ bound directly, instead of first
counting bad times, gives precisely C*sqrt D/p + C*D*sqrt D. -/
theorem first_order_action_point {d u D k r : ℝ} (p : ℕ) (hp : 1≤p)
    (hd : 0≤d) (hd1 : d≤1) (hu : 0<u) (hu2 : u≤1/2)
    (hk : 0<k) (hr : 0<r) (hku : k*r≤u) (hKL : QuantumLocal.binaryKL d u≤D) :
    let x := 1-2*d
    let y := 1-2*u
    |x^p-y^p| ≤ ((p:ℝ)*Real.exp (-(k*((p-1:ℕ):ℝ)*r)) +
      (if k*r≤16*D then 2/(k*r) else 0))*|x-y| := by
  dsimp only
  let x := 1-2*d
  let y := 1-2*u
  let B : ℝ := (p:ℝ)*Real.exp (-(k*((p-1:ℕ):ℝ)*r))
  let N := if k*r≤16*D then 2/(k*r) else 0
  have hB : 0≤B := by dsimp [B]; positivity
  have hN : 0≤N := by unfold N; split <;> positivity
  have hY : |y|≤1-u := abs_le.2 ⟨by dsimp [y]; linarith,by dsimp [y]; linarith⟩
  have hX : |x|≤1 := abs_le.2 ⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩
  have hGood (h : |x|≤1-u) : |x^p-y^p|≤B*|x-y| := by
    have he : 1-u≤Real.exp (-k*r) := by linarith [Real.add_one_le_exp (-k*r)]
    have H := QuantumLocal.power_first (h.trans he) (hY.trans he) (p-1)
    rw [Nat.sub_add_cancel hp, ← Real.exp_nat_mul, Nat.cast_sub hp] at H
    norm_num at H
    unfold B
    rw [Nat.cast_sub hp]
    norm_num
    convert H using 1
    congr 2
    ring
  by_cases hLayer : k*r≤16*D
  · by_cases hClose : |x-y|≤u
    · have h := abs_le.mp hClose
      have hx : |x|≤1-u := abs_le.2 ⟨by dsimp [y] at h; linarith, by dsimp [y] at h; linarith⟩
      exact (hGood hx).trans (mul_le_mul_of_nonneg_right (by linarith : B≤B+N) (abs_nonneg _))
    · have hxy : k*r≤|x-y| := hku.trans (lt_of_not_ge hClose).le
      have hpX : |x^p|≤1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hX
      have hpY : |y^p|≤1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hY.trans (by linarith))
      have H : |x^p-y^p|≤2 := by linarith only [(abs_sub (x^p) (y^p)).trans (add_le_add hpX hpY)]
      have hNn : N=2/(k*r) := if_pos hLayer
      have h2 : 2≤N*|x-y| := by
        rw [hNn]
        have hM := mul_le_mul_of_nonneg_left hxy (show 0≤2/(k*r) by positivity)
        have hS : 2/(k*r)*(k*r)=2 := div_mul_cancel₀ _ (mul_pos hk hr).ne'
        rwa [hS] at hM
      exact H.trans (h2.trans (mul_le_mul_of_nonneg_right (by linarith : N≤B+N) (abs_nonneg _)))
  · have hi := QuantumLocal.interior_of_small_entropy hd hd1 hu hu2 hKL
      ((lt_of_not_ge hLayer).le.trans hku)
    have h : |x|≤1-u := abs_le.2 ⟨by dsimp [x]; linarith [hi.2],by dsimp [x]; linarith [hi.1]⟩
    exact (hGood h).trans (mul_le_mul_of_nonneg_right (by linarith : B≤B+N) (abs_nonneg _))

end FiniteOrderHelper.QuantumScore
#print axioms FiniteOrderHelper.QuantumScore.first_order_action_point
