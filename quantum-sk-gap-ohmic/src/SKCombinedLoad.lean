module
public import SKPowerSquares

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

abbrev LoadIndex (n : ℕ) (s : Finset ℕ) := Bond n ⊕ CutIndex n s

def jointLoad (n : ℕ) (β γ : ℝ) (a : ℕ → ℝ) (s : Finset ℕ) : LoadIndex n s → History n → ℝ :=
  Sum.elim (scaledSite β) (sliceLoad id β γ a s)

def jointCost (n : ℕ) (β γ : ℝ) (s : Finset ℕ) : LoadIndex n s → ℝ :=
  Sum.elim (fun _ => |β / Real.sqrt (2*n)|) (featureCap γ s)

def jointWick (n : ℕ) (s : Finset ℕ) : LoadIndex n s → ℝ :=
  Sum.elim (renorm 1) 0

theorem load_tame (n : ℕ) (β γ : ℝ) (a : ℕ → ℝ) (s : Finset ℕ) (i : LoadIndex n s) :
    Tame (jointLoad n β γ a s i) := by
  cases i
  · exact scaled_tame β _
  exact slice_tame_load ..

theorem cost_covers (ha : ∀ i, a i ∈ Set.Icc (1:ℝ) 2) (β γ : ℝ)
    (s : Finset ℕ) (i : LoadIndex n s) (p : History n) :
    |jointLoad n β γ a s i p| ≤ jointCost n β γ s i := by
  cases i with
  | inl i =>
    have w : cavityAmp n^2 ≤ 1 := by
      rw [cavity_amp_sq,div_le_one (by positivity)]; linarith
    have b : |cavityAmp n| ≤ 1 := by nlinarith [sq_abs (cavityAmp n)]
    change |cavityAmp n * clockCoeff β p i| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) b).trans (bounded_coeff β (time_path p β) i)
  | inr i => exact feature_bound ha β γ s i p

theorem cost_squares (hn : 0 < n) (h : γ ≤ 1/2) (β : ℝ) (s : Finset ℕ) :
    2 * ∑ i, jointCost n β γ s i ^ 2 ≤ (n:ℝ)*(β^2+4) := by
  simp only [jointCost,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    sq_abs,div_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*(n:ℝ)),sum_const,
    card_univ,Bond,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  have j : (n:ℝ)*n*(β^2/(2*n)) = n*β^2/2 := by field_simp
  linarith [feature_squares hn h s]

theorem split_load (hn : 0 < n) (β γ : ℝ) (X : Kern) (a : ℕ → ℝ) (s : Finset ℕ)
    (J : Sample n) (g : PowerDraw n) (p : History n) :
    Real.exp (gScore (localMark β X) (jointLoad n β γ a s) 1 (jointWick n s)
      (Sum.elim J (flatPower s g)) p) =
    pathWeight β (cavityAmp n) (-(cavityAmp n^2*β^2/4)) X J p *
      Real.exp (pickedPart id β γ a s g p) := by
  rw [← tiltedBase_score hn,part_score]
  apply congrArg Real.exp
  simp only [gScore,tiltedBase,jointLoad,jointWick,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.one_apply]
  ring

-- REPORTS
end SK
end
end
#check SK.load_tame
#print axioms SK.load_tame
#check SK.cost_covers
#print axioms SK.cost_covers
#check SK.cost_squares
#print axioms SK.cost_squares
#check SK.split_load
#print axioms SK.split_load
