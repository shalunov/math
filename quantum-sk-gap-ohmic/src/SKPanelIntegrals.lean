module
public import SKPanelEstimate

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

variable {U V : Finset ℕ} {c d : ℝ}

variable {W : CovPanel m → ℝ} {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {ν : Measure (History 1)} [IsProbabilityMeasure ν] {ε t : ℝ}

theorem missing_abs (hn : 0 < n) (β : ℝ) (p q : Duo n 1) :
    rowDot (missingPart β) p q ≤ β^2 := by
  rw [rowDot,missing_dot hn]
  have a : cavityAmp n ^ 2 ≤ 1 := by
    rw [cavity_amp_sq,div_le_one (by positivity)];linarith
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (norm_nonneg _) (cross_unit ..))).trans
    ((mul_le_of_le_one_left (by positivity) a).trans (by linarith [sq_nonneg β]))

def gridBill (β : ℝ) (D : Kern) := β^2/2 + covBound β D

theorem grid_nonneg (β : ℝ) (D : Kern) : 0 ≤ gridBill β D := by
  unfold gridBill covBound;positivity

variable {ι : Type} [Fintype ι]

def evalAt (F : ι → Duo n 1 → ℝ) (ν : Measure (History 1)) (p : Fin m → History n) :=
  ∫ y, empiricalWick F (fun i => (p i,y i)) ∂iidPaths ν m

theorem eval_bound [NeZero m] (F : ι → Duo n 1 → ℝ)
    (l : ∀ a b, rowDot F a b ≤ β^2) (p : Fin m → History n) (y : Fin m → History 1) :
    |empiricalWick F (fun i => (p i,y i))| ≤ β^2/2 :=
  wick_abs (F:=empiricalF F (fun i => (p i,y i))) (fun _ => finite_tame _)
    (fun _ _ => l _ _) (sq_nonneg _)

theorem eval_int [NeZero m] {F : ι → Duo n 1 → ℝ} (k : ∀ i, Tame (F i))
    (l : ∀ a b, rowDot F a b ≤ β^2) (ν : Measure (History 1)) [IsProbabilityMeasure ν] :
    Integrable (evalAt (m:=m) F ν) (iidPaths μ m) :=
  ((sample_product μ ν m).integrable_comp_of_integrable (empirical_int k l (sq_nonneg _))).integral_prod_left

theorem abs_prob {P : Type} [MeasurableSpace P] {ξ : Measure P} [IsProbabilityMeasure ξ]
    {f : P → ℝ} {C : ℝ} (h : ∀ p, |f p| ≤ C) : |∫ p, f p ∂ξ| ≤ C := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=C) ?_).trans_eq (by simp)
  exact Eventually.of_forall fun p => (Real.norm_eq_abs _).trans_le (h p)

theorem eval_good [NeZero m] {F : ι → Duo n 1 → ℝ} (k : ∀ i, Tame (F i))
    (l : ∀ a b, rowDot F a b ≤ β^2) (p : Fin m → History n) (ν : Measure (History 1))
    [IsProbabilityMeasure ν] {Z : (Fin m → History 1) → ℝ} (z : Tame Z)
    {c : ℝ} (b : ∀ y, |empiricalWick F (fun i => (p i,y i)) - Z y| ≤ c) :
    |evalAt F ν p - ∫ y, Z y ∂iidPaths ν m| ≤ c := by
  have i : Tame (fun y : Fin m → History 1 => empiricalWick F (fun j => (p j,y j))) :=
    ⟨(empirical_wick_meas k m).comp (f:=fun y : Fin m → History 1 => fun j => (p j,y j))
      (by fun_prop),_,eval_bound F l p⟩
  rw [evalAt,← integral_sub (tame_int i) (tame_int z)]
  exact abs_prob b

theorem cost_outside {P : Type} [MeasurableSpace P] {ξ : Measure P} [IsProbabilityMeasure ξ]
    {f g : P → ℝ} (u : Integrable f ξ) (v : Integrable g ξ)
    {b C c : ℝ} (h : 0 ≤ b) (hc : 0 ≤ C) (S : Set P) (l : ξ.real S ≤ c)
    (w : ∀ᵐ p ∂ξ, |f p - g p| ≤ C) (r : ∀ p ∉ S, |f p - g p| ≤ b) :
    |(∫ p, f p ∂ξ) - ∫ p, g p ∂ξ| ≤ b + c*C := by
  rw [← integral_sub u v]
  exact abs_integral_le_integral_abs.trans
    ((mean_exception (S:=S) (u.sub v).abs h w r).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right l hc)))

theorem two_subs {A B C D a b : ℝ} (u : |A-B| ≤ a) (v : |C-D| ≤ b) :
    |(A-C)-(B-D)| ≤ a+b := by
  rw [show A-C-(B-D) = (A-B)-(C-D) by ring]
  exact (abs_sub ..).trans (add_le_add u v)

theorem row_upper (hn : 0 < n) (β : ℝ) (p q : Duo n 1) :
    rowDot (rowLoad β) p q ≤ β^2 := (le_abs_self _).trans (row_cap hn β p q)

def bathW (Γ β : ℝ) (X : Kern) (μ : Measure (History n)) :=
  wickValue (μ.prod (ringLaw Γ β X)) (fun _ => 0) (rowLoad β) -
    wickValue (μ.prod (freeLoops 1 Γ β)) (fun _ => 0) (missingPart β)

def idealBath (Γ : ℝ) (hb : 0 < β) (D X : Kern) (W : CovPanel m → ℝ) (p : Fin m → History n) :=
  scalarSample hb D (ringLaw Γ β X) W (observed β p)

theorem bathW_bound (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (X : Kern)
    (μ : Measure (History n)) [IsProbabilityMeasure μ] : |bathW Γ β X μ| ≤ β^2 := by
  have := free_prob hg hb 1
  have := ring_prob hg hb X
  exact (abs_sub ..).trans ((add_le_add
    (wick_abs (row_tame β) (row_upper hn β) (sq_nonneg _))
    (wick_abs (restore_tame β) (missing_abs hn β) (sq_nonneg _))).trans_eq (by ring))

theorem ideal_tame [NeZero m] (hg : 0 ≤ Γ) (hb : 0 < β) (D X : Kern) (w : WickExtension m W) :
    Tame (idealBath (n:=n) Γ hb D X W) := by
  have := ring_prob hg hb X
  exact pair_tame (r:=observed β) (compact_tame (scalar_sample_cont hb D w))
    ((edge_cont m).measurable.comp (overlap_panel_meas β m n))

-- REPORTS
end SK
end
end
#check SK.missing_abs
#print axioms SK.missing_abs
#check SK.grid_nonneg
#print axioms SK.grid_nonneg
#check SK.eval_bound
#print axioms SK.eval_bound
#check SK.eval_int
#print axioms SK.eval_int
#check SK.abs_prob
#print axioms SK.abs_prob
#check SK.eval_good
#print axioms SK.eval_good
#check SK.cost_outside
#print axioms SK.cost_outside
#check SK.two_subs
#print axioms SK.two_subs
#check SK.row_upper
#print axioms SK.row_upper
#check SK.bathW_bound
#print axioms SK.bathW_bound
#check SK.ideal_tame
#print axioms SK.ideal_tame
