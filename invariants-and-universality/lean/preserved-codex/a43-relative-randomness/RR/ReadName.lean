import RR.Binary
open RR.Transport RR.Enum RR.Cube
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat)
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open scoped Classical
namespace RR.Binary
noncomputable section

def matchPrefix (X : Record) (i n m : ℕ) :=
  ∀ j < n, Nat.pair (Nat.pair i j) (tapeNat m.testBit j) ∈ X

def positive (X : Record) (k : ℕ) :=
  ∃ n m, matchPrefix X (ii k) n m ∧
    ((side k = 0 ∧ uu k*2^n < dd k*num m.testBit n + vv k*2^n) ∨
    (side k ≠ 0 ∧ dd k*(num m.testBit n+1) + vv k*2^n < uu k*2^n))

theorem positive_test : Test positive := by
  have a : Num (fun t => uu t.unpair.1.unpair.1 * 2^t.unpair.1.unpair.2) := fun _ =>
    product (projL (projR (projR (projL .left)))) (twoPow (projR .left))
  have b : Num (fun t => vv t.unpair.1.unpair.1 * 2^t.unpair.1.unpair.2) := fun _ =>
    product (projL (projR (projR (projR (projL .left))))) (twoPow (projR .left))
  have d : Num (fun t => dd t.unpair.1.unpair.1) := fun _ => projL (projR (projL .left))
  have c : Dec (fun t => side t.unpair.1.unpair.1 = 0) := fun _ =>
    Check.eq (projR (projR (projR (projR (projL .left))))) (.const 0)
  have h := num_num (fun _ => .right) (fun _ => projR .left)
  unfold positive
  apply test_ex
  apply test_ex
  apply Test.and
  · unfold matchPrefix
    apply test_all (fun _ => projR .left)
    exact test_mem fun _ => .pair (.pair (projL (projL (projL .left))) .right)
      (digit_r (projR .left) .right)
  exact test_check fun O =>
    ((c O).and (Check.lt (a O) (.sum (product (d O) (h O)) (b O)))).or
    ((c O).not.and (Check.lt (.sum (product (d O) (.sum (h O) (.const 1))) (b O)) (a O)))

theorem via_prefix (r : Tape) (i : ℕ) (P : ℕ → ℕ → Prop) :
    (∃ n m, matchPrefix (graph r) i n m ∧ P n (num m.testBit n)) ↔
    ∃ n, P n (num (strip r i) n) := by
  constructor
  · rintro ⟨n,m,u,q⟩
    have e : ∀ j < n, m.testBit j = strip r i j :=
      fun j t => Prediction.same_bit ((graph_pair r (Nat.pair i j) _).mp (u j t))
    exact ⟨n,num_eq e ▸ q⟩
  rintro ⟨n,q⟩
  obtain ⟨m,_,w⟩ := bit_cover (strip r i) n
  refine ⟨n,m,fun j t => (graph_pair _ _ _).mpr (congrArg Bool.toNat (w j t)),?_⟩
  rwa [num_eq w]

theorem positive_iff (r : Tape) (k : ℕ) :
    positive (graph r) k ↔ k ∈ cuts (decode r) := by
  by_cases b : side k = 0
  · simp only [positive,b,true_and,ne_eq,not_true_eq_false,false_and,or_false,
      cuts,Set.mem_ofPred_eq,Cube.gap,ite_true,sub_pos,decode,lower]
    exact via_prefix r _ (fun n j => uu k*2^n < dd k*j + vv k*2^n)
  simp only [positive,b,false_and,ne_eq,not_false_eq_true,true_and,false_or,
    cuts,Set.mem_ofPred_eq,Cube.gap,ite_false,neg_pos,sub_neg,decode,upper]
  exact via_prefix r _ (fun n j => dd k*(j+1) + vv k*2^n < uu k*2^n)

theorem uniform_read :
    ∃ F, Operator F ∧ ∀ r : Tape, F (graph r) = cuts (decode r) :=
  ⟨_,positive_test,fun r => Set.ext (positive_iff r)⟩
end
end RR.Binary
