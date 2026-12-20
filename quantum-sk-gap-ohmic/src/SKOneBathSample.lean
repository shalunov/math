module
public import SKPanelIntegrals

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

def sampleBill (β : ℝ) (D : Kern) (m n : ℕ) (t ε r : ℝ) :=
  2*samplingBill (β^2) t m + 2*(frameCost β D * ε) + m^2*Real.exp (-(n*r)) * (2*gridBill β D)

theorem one_bath_sample [NeZero m] (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (w : WickExtension m W) (X : Kern) {r : ℝ} (l : Suppressed β ε r D μ)
    (e : 0 < ε) (h : |1-cavityAmp n^2| ≤ ε) (a : 0 < t) :
    |bathW Γ β X μ - ∫ p, idealBath Γ hb D X W p ∂iidPaths μ m| ≤ sampleBill β D m n t ε r := by
  have := free_prob hg hb 1
  have := ring_prob hg hb X
  let Z := evalAt (n:=n) (m:=m) (rowLoad β) (ringLaw Γ β X)
  let Y := evalAt (n:=n) (m:=m) (missingPart β) (freeLoops 1 Γ β)
  let f := idealBath (n:=n) Γ hb D X W
  have z : Integrable Z (iidPaths μ m) := eval_int (row_tame β) (row_upper hn β) _
  have y : Integrable Y (iidPaths μ m) := eval_int (restore_tame β) (missing_abs hn β) _
  have v := two_subs (split_wick (μ:=μ) (m:=m) (ringLaw Γ β X) (row_tame β) (row_upper hn β)
    (sq_nonneg _) a) (split_wick (μ:=μ) (m:=m) (freeLoops 1 Γ β) (restore_tame β)
      (missing_abs hn β) (sq_nonneg _) a)
  have i : |bathW Γ β X μ - ∫ p, Z p-Y p ∂iidPaths μ m| ≤ 2*samplingBill (β^2) t m := by
    rw [integral_sub z y,abs_sub_comm,two_mul]
    exact v
  obtain ⟨A,s,g⟩ := good_outside hb e l m
  rw [sampleBill,add_assoc]
  refine (abs_sub_le _ _ _).trans (add_le_add i ?_)
  refine cost_outside (f:=fun p => Z p-Y p) (g:=f) (z.sub y) (tame_int (ideal_tame hg hb D X w))
    (by have := frame_nonneg β D;positivity) (by have := grid_nonneg β D;positivity) A s ?_ ?_
  · filter_upwards with p
    have u : |Z p| ≤ β^2/2 := abs_prob (eval_bound (rowLoad β) (row_upper hn β) p)
    have b : |Y p| ≤ β^2/2 := abs_prob (eval_bound (missingPart β) (missing_abs hn β) p)
    have o : |f p| ≤ 2*covBound β D := scalar_sample_bound hb D w _
    exact (abs_sub ..).trans ((add_le_add ((abs_sub ..).trans (add_le_add u b)) o).trans_eq
      (by unfold gridBill;ring))
  intro p j
  have b := frame_errors hn hb w e h p (g p j)
  have i₁ := eval_good (row_tame β) (row_upper hn β) p (ringLaw Γ β X)
    (Z:=fun y => W (zPanel hb D (observed β p) y))
    ⟨z_meas hb D w _,_,z_bound hb D w _⟩ (fun y => (b y).1)
  have i₂ := eval_good (restore_tame β) (missing_abs hn β) p (freeLoops 1 Γ β)
    (tame_const (W (yPanel hb D (observed β p)))) (fun y => (b y).2)
  rw [integral_const,probReal_univ,one_smul] at i₂
  rw [two_mul]
  exact two_subs i₁ i₂

-- REPORTS
end SK
end
end
#check SK.one_bath_sample
#print axioms SK.one_bath_sample
