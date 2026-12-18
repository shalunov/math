module

public import MultiMask
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset Matrix
namespace Paper3.OpenGlue
open Paper3.PhysicalGlue Paper3.Labels
variable {n : ℕ}

def consecutiveReward (p : ℕ) (V : Spin n → ℝ) (δ α η : ℝ) (m : ℕ)
    (q : Profile n) (x y : Spin n) :=
  ∫ u in consecutiveMask p δ α η m q x y,
    Real.exp (work V (site q) x ((((m:ℝ)+1)*δ)) u) ∂Latest.rect _ (((m:ℝ)+1)*δ)

def consecutiveMatrix (p : ℕ) (V : Spin n → ℝ) (Γ δ α η : ℝ) (m : ℕ)
    (q : Profile n) : Matrix (Spin n) (Spin n) ℝ :=
  Matrix.of fun x y =>
    if finalSpin (site q) x = y then
      Γ^(∑ i,q i)/profileFactor q * consecutiveReward p V δ α η m q x y else 0

theorem consecutiveMatrix_zero (p : ℕ) (V : Spin n → ℝ) (Γ δ α η : ℝ) (q : Profile n) :
    consecutiveMatrix p V Γ δ α η 0 q = physicalOpenMatrix p V Γ δ α η q := by
  ext x y
  simp [consecutiveMatrix,physicalOpenMatrix,consecutiveReward,physicalOpenReward,consecutiveMask]

theorem final_split_profile (q : Profile n) (k : LeftFeasible q) (x : Spin n) :
    finalSpin (site (fun i=>q i-k.val i)) (finalSpin (site k.val) x) = finalSpin (site q) x := by
  unfold finalSpin
  rw [site_count,site_count,site_count,← parity_add]
  congr 1
  funext i
  exact Nat.add_sub_of_le (k.property i)

theorem total_split_q (q : Profile n) (k : LeftFeasible q) :
    (∑ i,k.val i)+(∑ i,(q i-k.val i))=∑ i,q i := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  exact Nat.add_sub_of_le (k.property i)

theorem consecutiveMatrix_succ (p : ℕ) (V : Spin n → ℝ) (Γ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (α η : ℝ) (m : ℕ) (q : Profile n) :
    consecutiveMatrix p V Γ δ α η (m+1) q =
      ∑ k : LeftFeasible q, physicalOpenMatrix p V Γ δ α η k.val *
        consecutiveMatrix p V Γ δ α η m (fun i=>q i-k.val i) := by
  ext x y
  rw [Matrix.sum_apply]
  have he (k : LeftFeasible q) :
      ((physicalOpenMatrix p V Γ δ α η k.val) *
        consecutiveMatrix p V Γ δ α η m (fun i=>q i-k.val i)) x y =
        if finalSpin (site q) x=y then
        Γ^(∑ i,q i) * (profileFactor k.val * profileFactor (fun i=>q i-k.val i))⁻¹ *
        (physicalOpenReward p V δ α η k.val x (finalSpin (site k.val) x) *
         consecutiveReward p V δ α η m (fun i=>q i-k.val i) (finalSpin (site k.val) x) y)
        else 0 := by
    rw [Matrix.mul_apply, sum_eq_single (finalSpin (site k.val) x)]
    · unfold physicalOpenMatrix consecutiveMatrix
      rw [Matrix.of_apply,Matrix.of_apply,if_pos rfl,final_split_profile]
      split
      · rw [← total_split_q q k,pow_add,mul_inv]
        ring
      · simp
    · intro z _ hz; simp [physicalOpenMatrix,Ne.symm hz]
    · simp
  simp_rw [he]
  simp only [consecutiveMatrix,Matrix.of_apply]
  by_cases h : finalSpin (site q) x=y
  · simp only [if_pos h,consecutiveReward]
    have hl : (((m+1:ℕ):ℝ)+1)*δ = ((m:ℝ)+2)*δ := by push_cast; ring
    rw [hl]
    have hu := consecutive_first_cut p V hδ α η m q x y
    rw [div_mul_eq_mul_div,mul_div_assoc,hu,mul_sum]
    apply sum_congr rfl
    intro k _
    unfold physicalOpenReward
    ring
  · simp [h]

#print axioms consecutiveMatrix_succ
end Paper3.OpenGlue

