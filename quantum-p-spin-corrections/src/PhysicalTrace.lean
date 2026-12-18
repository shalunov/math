module

public import FrozenMaskedProfile
@[expose] public section

noncomputable section
open MeasureTheory Finset Matrix
namespace Paper3.PhysicalGlue
open Paper3.Labels
variable {n : ℕ}

abbrev CappedHalf (n K : ℕ) := {q : Profile n // 2*(∑ i, q i)<K}
abbrev CappedCut (n K : ℕ) := {a : FeasCut n // 2*(∑ i, a.val.1 i)<K}
abbrev CappedPair (n K : ℕ) :=
  {a : ClosedPair n // (∑ i, a.val.1 i)+(∑ i,a.val.2 i)<K}

def capHalfEmbedding (n K : ℕ) : CappedHalf n K ↪ (Fin n → Fin K) where
  toFun q i := ⟨q.val i,by
    have h : q.val i ≤ ∑ j, q.val j :=
      single_le_sum (fun j _ => Nat.zero_le (q.val j)) (mem_univ i)
    have hq := q.property
    omega⟩
  inj' := by
    intro q r he
    apply Subtype.ext
    funext i
    exact congrArg Fin.val (congrFun he i)

instance (n K : ℕ) : Fintype (CappedHalf n K) := by
  letI := Finite.of_injective (capHalfEmbedding n K) (capHalfEmbedding n K).injective
  exact Fintype.ofFinite _

def capCutSigma (n K : ℕ) : (Σ q : CappedHalf n K, LeftFeasible q.val) ≃ CappedCut n K where
  toFun z := ⟨⟨(z.1.val,z.2.val),z.2.property⟩,z.1.property⟩
  invFun a := ⟨⟨a.val.val.1,a.property⟩,⟨a.val.val.2,a.val.property⟩⟩
  left_inv z := by cases z; rfl
  right_inv a := by cases a; rfl

instance (n K : ℕ) : Fintype (CappedCut n K) :=
  Fintype.ofEquiv _ (capCutSigma n K)

instance (n K : ℕ) : Fintype (CappedPair n K) :=
  Fintype.ofEquiv _ (closed_cut_cap_equiv n K)

def profileFactor (k : Profile n) : ℝ := ∏ i, ((k i).factorial:ℝ)

def physicalOpenReward (p : ℕ) (V : Spin n → ℝ) (L α η : ℝ) (k : Profile n) (x y : Spin n) :=
  ∫ u in frozenBlockMask p L α η k x y, Real.exp (work V (site k) x L u) ∂Latest.rect _ L

/-- One term in the actual all-count, entrywise nonnegative open block matrix. -/
def physicalOpenMatrix (p : ℕ) (V : Spin n → ℝ) (Γ L α η : ℝ) (k : Profile n) :
    Matrix (Spin n) (Spin n) ℝ :=
  Matrix.of (fun x y =>
    if finalSpin (site k) x = y then
      Γ^(∑ i, k i) / profileFactor k * physicalOpenReward p V L α η k x y
    else 0)

def cappedClosedOriginal (K p : ℕ) (V : Spin n → ℝ) (Γ L R α η : ℝ) : ℝ :=
  (∑ x : Spin n, ∑ q : CappedHalf n K,
    Γ^(2*(∑ i,q.val i)) *
      ((∫ w, selectedProfileReward q.val L R V x (frozenMaskLeft p L α η x)
       (frozenMaskRight p R α η q.val x) w ∂Latest.rect (Slots q.val) (L+R)) / symmetryFactor q.val)) /
    (2:ℝ)^n

def cappedOpenProduct (K p : ℕ) (V : Spin n → ℝ) (Γ L R α η : ℝ) : Matrix (Spin n) (Spin n) ℝ :=
  ∑ z : CappedPair n K,
    physicalOpenMatrix p V Γ L α η z.val.val.1 * physicalOpenMatrix p V Γ R α η z.val.val.2

theorem closed_profile_matrix_diagonal (q : Profile n) (k : LeftFeasible q)
    (p : ℕ) (V : Spin n → ℝ) (Γ L R α η : ℝ) (x : Spin n) :
    (physicalOpenMatrix p V Γ L α η k.val *
      physicalOpenMatrix p V Γ R α η (fun i => 2*q i-k.val i)) x x =
      Γ^(2*(∑ i,q i)) *
      (profileFactor k.val * profileFactor (fun i => 2*q i-k.val i))⁻¹ *
      (physicalOpenReward p V L α η k.val x (finalSpin (site k.val) x) *
        physicalOpenReward p V R α η (fun i => 2*q i-k.val i) (finalSpin (site k.val) x) x) := by
  rw [Matrix.mul_apply, sum_eq_single (finalSpin (site k.val) x)]
  · simp only [physicalOpenMatrix,Matrix.of_apply,if_pos rfl,if_pos (frozen_pair_reaches_start q k x)]
    have he : (∑ i, k.val i)+(∑ i, (2*q i-k.val i)) = 2*(∑ i,q i) := by
      rw [← sum_add_distrib,mul_sum]
      apply sum_congr rfl
      intro i _
      have h := k.property i
      omega
    rw [← he,pow_add,mul_inv]
    simp only [if_true]
    ring
  · intro y _ hy; simp [physicalOpenMatrix,Ne.symm hy]
  · simp

/-- The exact finite cap trace of two open physical block kernels. No positivity
    or evenness of either individual open block is assumed. -/
theorem capped_original_eq_open_trace (K p : ℕ) (V : Spin n → ℝ) (Γ : ℝ)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (α η : ℝ) :
    cappedClosedOriginal K p V Γ L R α η =
      (cappedOpenProduct K p V Γ L R α η).trace / (2:ℝ)^n := by
  unfold cappedClosedOriginal cappedOpenProduct Matrix.trace
  congr 1
  apply sum_congr rfl
  intro x _
  simp only [Matrix.diag_apply,Matrix.sum_apply]
  rw [← (closed_cut_cap_equiv n K).sum_comp]
  rw [← (capCutSigma n K).sum_comp,Fintype.sum_sigma]
  apply sum_congr rfl
  intro q _
  rw [frozen_closed_profile_glue q.val p V x hL hR α η,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  change Γ^(2*(∑ i,q.val i)) * _ =
    (physicalOpenMatrix p V Γ L α η k.val *
      physicalOpenMatrix p V Γ R α η (fun i => 2*q.val i-k.val i)) x x
  rw [closed_profile_matrix_diagonal q.val k p V Γ L R α η x]
  unfold profileFactor physicalOpenReward frozenMaskLeft frozenMaskRight
  ring

#print axioms closed_profile_matrix_diagonal
#print axioms capped_original_eq_open_trace
end Paper3.PhysicalGlue

