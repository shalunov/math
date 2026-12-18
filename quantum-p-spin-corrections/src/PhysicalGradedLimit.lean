module

public import PhysicalGradedChain
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset Matrix
namespace Paper3.PhysicalGlue
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem chain_entry_nonneg (G : ℕ → Matrix ι ι ℝ) (hG : ∀ j x y, 0 ≤ G j x y) :
    ∀ m j x y, 0 ≤ gradedBlockChain G m j x y := by
  intro m
  induction m with
  | zero =>
    intro j x y
    simp only [gradedBlockChain]
    split <;> by_cases h : x=y <;> simp [Matrix.one_apply,h]
  | succ m hm =>
    intro j x y
    rw [chain_entry]
    exact sum_nonneg fun z _ => sum_nonneg fun ab _ => mul_nonneg (hG _ _ _) (hm _ _ _)

theorem chain_entry_summable (G : ℕ → Matrix ι ι ℝ) (hG : ∀ j x y, 0 ≤ G j x y)
    (hS : ∀ x y, Summable (fun j => G j x y)) :
    ∀ m x y, Summable (fun j => gradedBlockChain G m j x y) := by
  intro m
  induction m with
  | zero =>
    intro x y
    have he (j : ℕ) : gradedBlockChain G 0 j x y = if j=0 then (1:Matrix ι ι ℝ) x y else 0 := by
      by_cases h : j=0 <;> simp [gradedBlockChain,h]
    simp_rw [he]
    exact (hasSum_ite_eq (0:ℕ) _).summable
  | succ m ih =>
    intro x y
    have hs (z : ι) : Summable (fun j => ∑ ab ∈ Finset.antidiagonal j,
        G ab.1 x z * gradedBlockChain G m ab.2 z y) := by
      let f : ℕ → ℝ := fun j => G j x z
      let g : ℕ → ℝ := fun j => gradedBlockChain G m j z y
      have ht : Summable (fun ab : ℕ × ℕ => f ab.1 * g ab.2) :=
        Summable.mul_of_nonneg (hS x z) (ih z y) (fun j => hG j x z)
          (fun j => chain_entry_nonneg G hG m j z y)
      exact summable_sum_mul_antidiagonal_of_summable_mul (f:=f) (g:=g) ht
    exact (summable_sum (s:=univ) (fun z _ => hs z)).congr
      (fun j => (chain_entry G m j x y).symm)

theorem chain_tsum_eq_pow (G : ℕ → Matrix ι ι ℝ) (hG : ∀ j x y, 0 ≤ G j x y)
    (hS : ∀ x y, Summable (fun j => G j x y)) :
    ∀ m x y, (∑' j, gradedBlockChain G m j x y) =
      (Matrix.of (fun x y => ∑' j, G j x y) ^ m) x y := by
  intro m
  induction m with
  | zero =>
    intro x y
    have he (j : ℕ) : gradedBlockChain G 0 j x y = if j=0 then (1:Matrix ι ι ℝ) x y else 0 := by
      by_cases h : j=0 <;> simp [gradedBlockChain,h]
    simp_rw [he]
    rw [pow_zero,tsum_eq_single 0]
    · simp
    · intro j hj; simp [hj]
  | succ m ih =>
    intro x y
    rw [pow_succ',mul_apply]
    simp_rw [chain_entry]
    let f (z : ι) (j : ℕ) := G j x z
    let g (z : ι) (j : ℕ) := gradedBlockChain G m j z y
    have hm (z : ι) : Summable (fun ab : ℕ × ℕ => f z ab.1 * g z ab.2) :=
      Summable.mul_of_nonneg (hS x z) (chain_entry_summable G hG hS m z y)
        (fun j => hG j x z) (fun j => chain_entry_nonneg G hG m j z y)
    have hs (z : ι) : Summable (fun j => ∑ ab ∈ Finset.antidiagonal j, f z ab.1 * g z ab.2) :=
      summable_sum_mul_antidiagonal_of_summable_mul (f:=f z) (g:=g z) (hm z)
    change (∑' j, ∑ z : ι, ∑ ab ∈ Finset.antidiagonal j, f z ab.1 * g z ab.2) = _
    rw [Summable.tsum_finsetSum (fun z _ => hs z)]
    apply sum_congr rfl
    intro z _
    rw [Matrix.of_apply,← ih]
    symm
    exact Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal (f:=f z) (g:=g z)
      (hS x z) (chain_entry_summable G hG hS m z y) (hm z)

theorem graded_chain_trace_limit {n : ℕ} (M p : ℕ) (V : Spin n → ℝ) {Γ L : ℝ}
    (hΓ : 0 ≤ Γ) (hL : 0 ≤ L) (α η : ℝ) :
    Tendsto (fun K => ∑ x : Spin n, ∑ j ∈ range K,
      gradedBlockChain (physicalOpenGrade p V Γ L α η) M j x x) atTop
      (𝓝 ((physicalOpenKernel p V Γ L α η)^M).trace) := by
  let G := physicalOpenGrade p V Γ L α η
  have hG (j) (x y : Spin n) : 0 ≤ G j x y := (grade_dominated p V hΓ hL α η j x y).1
  have hS (x y : Spin n) : Summable (fun j => G j x y) := physical_open_summable p V hΓ hL α η x y
  have h (x : Spin n) := (chain_entry_summable G hG hS M x x).hasSum.tendsto_sum_nat
  simp_rw [chain_tsum_eq_pow G hG hS M] at h
  exact tendsto_finset_sum _ (fun x _ => h x)

#print axioms chain_entry_summable
#print axioms graded_chain_trace_limit
end Paper3.PhysicalGlue

