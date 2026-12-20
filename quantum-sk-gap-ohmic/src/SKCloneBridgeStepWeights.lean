module
public import SKCloneBridgeNoEscape

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal Classical BigOperators
namespace SK

/-- Exact discrete integration by parts for the Stieltjes exponent
    in the original bridge law. The terminal atom is the LEFT
    coefficient a(n), not a value after the terminal jump. -/
theorem clone_step_bridge_exponent (a G : ℕ→ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), a i*(G (i+1)-G i))-G (n+1) =
      -a 0*G 0-(1-a n)*G (n+1)-
        (∑ i ∈ range n, (a (i+1)-a i)*G (i+1)) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
      rw [Finset.sum_range_succ (f:=fun i=>a i*(G (i+1)-G i)) (n:=n+1),
        Finset.sum_range_succ (f:=fun i=>(a (i+1)-a i)*G (i+1)) (n:=n)]
      change ((∑ i ∈ range (n+1), a i*(G (i+1)-G i)) +
          a (n+1)*(G (n+2)-G (n+1)))-G (n+2) =
        -a 0*G 0-(1-a (n+1))*G (n+2)-
          ((∑ i ∈ range n, (a (i+1)-a i)*G (i+1))+(a (n+1)-a n)*G (n+1))
      linarith only [ih]

/-- Multiplication of the actual tilted heat-step density ratios and
    division by the terminal partition retains the initial normalizer
    and all strictly-above-s mass. No Gaussian bridge factorization is
    asserted by this algebraic statement. -/
theorem clone_step_bridge_density_product (a G : ℕ→ℝ) (n : ℕ) :
    (∏ i ∈ range (n+1), Real.exp (a i*(G (i+1)-G i)))/Real.exp (G (n+1)) =
      Real.exp (-a 0*G 0) * Real.exp (-(1-a n)*G (n+1)-
        (∑ i ∈ range n, (a (i+1)-a i)*G (i+1))) := by
  rw [← Real.exp_sum,← Real.exp_sub,clone_step_bridge_exponent,← Real.exp_add]
  congr 1
  ring

theorem clone_step_bridge_mass (a : ℕ→ℝ) (n : ℕ) :
    (1-a n)+(∑ i ∈ range n, (a (i+1)-a i))=1-a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih]

/-- On the exact strictly-above-start mesh, every point including
    the endpoint has positive bridge coefficient. A nonzero retained
    total atom mass therefore gives strictly positive weighted slope. -/
theorem clone_step_bridge_positive_slope (a : ℕ→ℝ) (w : ℕ→ℝ) (n : ℕ)
    (ha : Monotone a) (ha₁ : a n≤1) (ha₀ : a 0<1)
    (hw : ∀ i≤n,0<w i) :
    0<(1-a n)*w n + ∑ i ∈ range n, (a (i+1)-a i)*w i := by
  let b : ℝ := (range (n+1)).inf' (⟨0,mem_range.mpr (Nat.succ_pos n)⟩) w
  have hb : 0<b := by
    have h : ∀ i∈range (n+1),0<w i := fun i hi=>hw i (Nat.lt_succ_iff.mp (mem_range.mp hi))
    exact (Finset.lt_inf'_iff (s:=range (n+1)) (f:=w) (a:=0) _).mpr h
  have hbw (i : ℕ) (hi : i≤n) : b≤w i := inf'_le w (mem_range.mpr (Nat.lt_succ_iff.mpr hi))
  have hn : 0≤1-a n := sub_nonneg.mpr ha₁
  have hs : b*(∑ i ∈ range n, (a (i+1)-a i)) ≤
      ∑ i ∈ range n, (a (i+1)-a i)*w i := by
    rw [mul_sum]
    exact sum_le_sum (fun i hi=>by
      rw [mul_comm b]
      exact mul_le_mul_of_nonneg_left (hbw i (mem_range.mp hi).le) (sub_nonneg.mpr (ha (Nat.le_succ _))))
  have htot : b*((1-a n)+(∑ i ∈ range n, (a (i+1)-a i))) ≤
      (1-a n)*w n + ∑ i ∈ range n, (a (i+1)-a i)*w i := by
    rw [mul_add,mul_comm b (1-a n)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hbw n le_rfl) hn) hs
  rw [clone_step_bridge_mass] at htot
  exact (mul_pos hb (sub_pos.mpr ha₀)).trans_le htot

end SK
end
end
#print axioms SK.clone_step_bridge_density_product
#print axioms SK.clone_step_bridge_mass
#print axioms SK.clone_step_bridge_positive_slope
