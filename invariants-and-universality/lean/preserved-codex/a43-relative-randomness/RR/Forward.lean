import RR.Name
import RR.Approximation
open MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Transport RR.Enum
namespace RR.Cube
noncomputable section
open scoped Classical

def bits (X : Record) (m j : ℕ) :=
  ∀ i < j, Nat.pair 1 (Nat.pair i (tapeNat m.testBit i)) ∈ X

def witness (b : ℕ) (X : Record) (i : ℕ) :=
  ∃ j m : ℕ, bits X m j ∧ Nat.pair 0 (shifted i.unpair.2 (i.unpair.1 * 4^j)
    (pre m.testBit j + (1-b)) b) ∈ X

theorem witness_test (b : ℕ) : Test (witness b) := by
  unfold witness
  apply test_ex
  apply test_ex
  apply Test.and
  · unfold bits
    apply test_all (fun _ => projR .left)
    exact test_mem fun _ => .pair (.const 1) (.pair .right (digit_r (projR .left) .right))
  exact test_mem fun O => .pair (.const 0)
    (shifted_num (fun _ => projR (projL .left))
      (scale_num (fun _ => projL (projL .left)) (fun _ => projR .left))
      (fun U => (pre_num (fun _ => .right) (fun _ => projR .left) U).sum (.const _)) b O)

theorem witness_exact (a : Point) (r : Tape) (b i : ℕ) :
    witness b (columns (cuts a) (graph r)) i ↔
      ∃ j : ℕ, shifted i.unpair.2 (i.unpair.1 * 4^j)
        (pre r j + (1-b)) b ∈ cuts a := by
  constructor
  · rintro ⟨j,m,h,u⟩
    have e : pre m.testBit j = pre r j :=
      pre_eq fun i hi => Prediction.same_bit
        ((graph_pair _ _ _).mp ((col_one _ _ _).mp (h i hi)))
    rw [e] at u
    exact ⟨j,(col_zero _ _ _).mp u⟩
  rintro ⟨j,h⟩
  obtain ⟨m,_,u⟩ := bit_cover r j
  refine ⟨j,m,fun i hi => (col_one _ _ _).mpr ((graph_pair _ _ _).mpr
      (congrArg Bool.toNat (u i hi))),(col_zero _ _ _).mpr ?_⟩
  rwa [pre_eq u]

theorem zero_exact (a : Point) (r : Tape) (i : ℕ) :
    witness 0 (columns (cuts a) (graph r)) i ↔ Pos r (value a i) := by
  rw [witness_exact]
  unfold Pos value
  apply exists_congr
  intro j
  rw [shifted_low]
  push_cast
  ring_nf

theorem one_exact (a : Point) (r : Tape) (i : ℕ) :
    witness 1 (columns (cuts a) (graph r)) i ↔ Neg r (value a i) := by
  rw [witness_exact]
  unfold Neg value
  apply exists_congr
  intro j
  rw [shifted_high]
  simp only [Nat.sub_self,add_zero]
  push_cast
  ring_nf

def forward (X : Record) : Record := {p |
    (p.unpair.1.unpair.1 = 0 ∧ Nat.pair 1 (Nat.pair p.unpair.1.unpair.2 p.unpair.2) ∈ X) ∨
    (p.unpair.1.unpair.1 ≠ 0 ∧
      ((p.unpair.2 = 1 ∧ witness 0 X p.unpair.1) ∨ (p.unpair.2 = 0 ∧ witness 1 X p.unpair.1)))}

theorem forward_op : Operator forward :=
  ((test_check fun _ => Check.eq (projL .left) (.const 0)).and
    (test_mem fun _ => .pair (.const 1) (.pair (projR .left) .right))).or
    ((test_check fun _ => (Check.eq (projL .left) (.const 0)).not).and
      (((test_check fun _ => Check.eq .right (.const 1)).and
        ((witness_test 0).sub fun _ => .left)).or
      ((test_check fun _ => Check.eq .right (.const 0)).and
        ((witness_test 1).sub fun _ => .left))))

theorem forward_ae (a : Point) : ∀ᵐ r ∂fairHaar,
    forward (columns (cuts a) (graph r)) = graph (name a r) := by
  have h : ∀ᵐ r ∂fairHaar, ∀ i, Pos r (value a i) ∨ Neg r (value a i) :=
    ae_all_iff.mpr fun i => no_tie _
  filter_upwards [h] with r hr
  ext p
  change _ ↔ p.unpair.2 = tapeNat (name a r) p.unpair.1
  simp only [forward,Set.mem_ofPred_eq,col_one,graph_pair,zero_exact,one_exact,tapeNat,name]
  by_cases u : p.unpair.1.unpair.1 = 0
  · simp [u]
  rcases hr p.unpair.1 with t|t
  · simp [u,t,show ¬Neg r (value a p.unpair.1) from disjoint t]
  simp [u,t,show ¬Pos r (value a p.unpair.1) from fun d => disjoint d t]

theorem name_measurable (a : Point) : Measurable (name a) := by
  have pre_m (j : ℕ) : Measurable (fun r => pre r j) := by
    induction j with
    | zero => exact measurable_const
    | succ j ih =>
      simp only [pre,tapeNat]
      exact (measurable_of_countable (fun p : ℕ × Bool => 4*p.1 + 2*p.2.toNat)).comp
        (ih.prodMk (measurable_pi_apply j))
  have pos_m (x : ℝ) : MeasurableSet {r | Pos r x} := by
    simp only [Pos,Set.ofPred_exists]
    exact MeasurableSet.iUnion fun j => (Set.to_countable
      {k : ℕ | (k : ℝ) + 1 < 4^j * x}).measurableSet.preimage (pre_m j)
  apply Measurable.of_eval
  intro i
  unfold name
  by_cases e : i.unpair.1 = 0
  · simp only [e,ite_true]
    exact measurable_pi_apply _
  simp only [e,ite_false]
  apply measurable_to_countable'
  intro v
  change MeasurableSet {r | decide (Pos r (value a i)) = v}
  cases v with
  | true => simpa using pos_m (value a i)
  | false => simpa only [decide_eq_false_iff_not,Set.compl_ofPred] using (pos_m (value a i)).compl

theorem fixed_name (a : Point) :
    Measurable (name a) ∧ ∀ᵐ r ∂fairHaar,
      Reduces (graph (name a r)) (columns (cuts a) (graph r)) ∧
      Reduces (columns (cuts a) (graph r)) (graph (name a r)) := by
  refine ⟨name_measurable _,?_⟩
  filter_upwards [forward_ae a] with r h
  exact ⟨⟨forward,forward_op,h⟩,reverse _ _⟩

end
end RR.Cube
