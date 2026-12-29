import RR.MaxCuts
open MeasureTheory Set RR.Cube RR.Enum RR.Transport
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open scoped Classical
namespace RR.Laws
noncomputable section
def budget (v : ℕ) : ℝ := 1/(v+1:ℕ)
theorem budget_pos (v : ℕ) : 0 < budget v := by unfold budget; positivity
theorem budget_le (v : ℕ) : budget v ≤ 1 := by
  unfold budget
  apply div_le_self zero_le_one
  exact_mod_cast (Nat.succ_pos v)

def terms (X : Record) (p : ℕ) :=
  termTest 1 (p.unpair.1.unpair.2+1) (row p.unpair.1.unpair.1 X) p.unpair.2

theorem variable_query (j : ℕ) :
    Num (fun p => Nat.pair p.unpair.1.unpair.1
      (query 1 (p.unpair.1.unpair.2+1) p.unpair.2 j)) := by
  intro O
  have d : ActualTotalRecursiveIn O (fun p => dd p.unpair.2) := projL (projR .right)
  have a : ActualTotalRecursiveIn O (fun p => uu p.unpair.2) := projL (projR (projR .right))
  have b : ActualTotalRecursiveIn O (fun p => vv p.unpair.2) := projL (projR (projR (projR .right)))
  have v : ActualTotalRecursiveIn O (fun p => p.unpair.1.unpair.2 + 1) :=
    .sum (projR .left) (.const 1)
  have w : ActualTotalRecursiveIn O (fun p => weight (p.unpair.1.unpair.2+1) (ii p.unpair.2)) :=
    product v (product (.const 2) (twoPow (product (.const 2) (projL .right))))
  exact .pair (projL .left) (.pair (projL .right) (.pair (product d v) (.pair
    ((product d (.const 1)).sum (product b w)) (.pair (product a w) (.const j)))))

theorem terms_test : Test terms := by
  have a : Num (fun p => uu p.unpair.2) := fun _ => projL (projR (projR .right))
  have b : Num (fun p => vv p.unpair.2) := fun _ => projL (projR (projR (projR .right)))
  have c : Dec (fun p => side p.unpair.2 = 0) := fun _ =>
    Check.eq (projR (projR (projR (projR .right)))) (.const 0)
  exact ((test_check c).and ((test_check (fun O => Check.lt (a O) (b O))).or
      (test_mem (variable_query 1)))).or
    ((test_check (fun O => (c O).not)).and
      ((test_check (fun O => Check.lt (b O) (a O))).and (test_mem (variable_query 0))))

def scales (μ : ℕ → Law) (z : Point) : Record :=
  {p | p.unpair.2 ∈ realCuts (term z (batch μ p.unpair.1.unpair.1)
    (budget p.unpair.1.unpair.2))}
theorem scales_cuts (μ : ℕ → Law) (z : Point) : Reduces (scales μ z) (maxima μ z) := by
  have r (n : ℕ) : row n (maxima μ z) = realCuts (fun j => high z j (batch μ n)) := by
    ext t; simp [Enum.row,maxima]
  refine ⟨_,terms_test,?_⟩
  ext p
  simp only [Set.mem_ofPred_eq,terms,scales,r,
    term_result _ _ (Nat.succ_pos _),budget,Nat.cast_one]

def sizes (μ : ℕ → Law) (z : Point) (n v : ℕ) := radius z (batch μ n) (budget v)
def sizeCuts (μ : ℕ → Law) (z : Point) : Record :=
  {p | p.unpair.2 ∈ realCuts (fun _ => sizes μ z p.unpair.1.unpair.1 p.unpair.1.unpair.2)}

theorem sizes_cuts (μ : ℕ → Law) (z : Point) : Reduces (sizeCuts μ z) (scales μ z) := by
  have t : Test (fun X p => sumTest (row p.unpair.1 X) p.unpair.2) := by
    apply Operator.query (F:=fun X => {p | sumTest X p})
      (P:=fun X p j => Nat.pair p.unpair.1 j ∈ X) sum_test (fun _ => .right)
    exact test_mem (fun _ => .pair (projL .left) .right)
  have r (a : ℕ) : row a (scales μ z) = realCuts (term z (batch μ a.unpair.1)
      (budget a.unpair.2)) := by
    ext k; simp [Enum.row,scales]
  refine ⟨_,t,?_⟩
  ext p
  simp only [Set.mem_ofPred_eq,sizeCuts,sizes,r,sum_result _ _ (budget_le _)]

/-- A single program from the strict upper point, uniform in both the
number of laws (initial segment) and the reciprocal probability target. -/
theorem effective_radii {a z : Point} (h : Reduces (cuts a) (cuts z))
    (s : ¬ Reduces (cuts z) (cuts a)) {μ : ℕ → Law}
    (u : Reduces (allCuts (suite bumps) μ) (cuts a)) :
    Reduces (sizeCuts μ z) (cuts z) ∧ ∀ n v, 0 < sizes μ z n v ∧ sizes μ z n v ≤ 1 ∧
      ∀ i < n, (μ i : Measure Point).real (ball z (sizes μ z n v)) < budget v := by
  refine ⟨(sizes_cuts μ z).trans ((scales_cuts μ z).trans
    ((max_cuts μ z).trans (bump_cuts h u))),fun n v => ?_⟩
  have t (w : Measure Point) (l : w ∈ batch μ n) : IsProbabilityMeasure w ∧ w.real {z} = 0 := by
    obtain ⟨i,_,rfl⟩ := (batch_spec μ n _).mp l
    exact ⟨inferInstance,non_atomic s u i⟩
  obtain ⟨p,b,g⟩ := radius_spec _ (budget_pos v) (budget_le v) t
  exact ⟨p,b,fun i hi => g _ ((batch_spec μ n _).mpr ⟨i,hi,rfl⟩)⟩
end
end RR.Laws
