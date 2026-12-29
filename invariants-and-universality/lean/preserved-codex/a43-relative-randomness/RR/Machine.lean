import RR.State
import RR.FairPlay
open RR.Transport RR.Enum RR.Generators RR.Lottery RR.Prune
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat)
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open scoped Classical
namespace RR.Process
noncomputable section
variable {r m : ℕ} (P : Process (Letter r) m)

def evaluate (j : Fin m) (X : Record) :=
  outcome P.F m j.val (fun i => row (Words.letter i) X)
theorem evaluate_op (j : Fin m) : Operator (P.evaluate j) :=
  vote_op (L:=fun i X => P.F i (row (Words.letter i) X))
    (fun i => (P.op i).comp (row_op _)) (fun z => 5*m+j.val < z) (fun h u => u.trans_le h)

def trials (b : Code (Fin m)) : Enum.Tree (Letter r) :=
  ⟨leaf,Lottery.select b P.evaluate,move,leaf_op,select_op b P.evaluate_op,move_op⟩

theorem trial_state (b : Code (Fin m)) (Y : Record) (n : ℕ) (g : List (Letter r)) (v t : Tape) :
    (P.trials b).run n (state t Y g v) = P.replay b Y n g t := by
  induction n generalizing g v t with
  | zero => exact leaf_state _ _ _ _
  | succ n ih =>
    rw [Enum.Tree.run]
    change Lottery.select b P.evaluate (columns (state t Y g v)
      (pack (fun i => (P.trials b).run n (move i (state t Y g v))))) = _
    rw [select_exact,evaluate,replay]
    simp only [row_pack,move_state,ih]

def matchesBlock (X : Record) (j : ℕ) :=
  ∀ i < len j, Nat.pair i (tapeNat (path j).testBit i) ∈ bitOf X

theorem matchesBlock_test : Test matchesBlock := by
  unfold matchesBlock
  apply test_all (fun _ => projL .left)
  exact ((row_op 1).comp ((row_op 1).comp (row_op 1))).test.sub fun _ =>
    .pair .right (digit_r (projR (projL .left)) .right)

theorem matchesBlock_state (t : Tape) (Y : Record) (g : List (Letter r)) (v : Tape) (j : ℕ) :
    matchesBlock (state t Y g v) j ↔ v ∈ block j := by
  simp only [matchesBlock,state,bitOf,right_row,graph_pair]
  exact ⟨fun h i => (Prediction.same_bit (h i i.isLt)).symm,
    fun h i hi => congrArg Bool.toNat (h ⟨i,hi⟩).symm⟩

def checkLeaf (b : Code (Fin m)) (X : Record) : Record := {p |
  matchesBlock X p.unpair.1 ∧ Nat.pair p.unpair.2 (out p.unpair.1) ∈ (P.trials b).allRuns X}

theorem checkLeaf_op (b : Code (Fin m)) : Operator (P.checkLeaf b) :=
  (matchesBlock_test.sub fun _ => .left).and
    ((P.trials b).all_op.test.sub fun _ => .pair .right (projR .left))

def walks (a : Code (Letter r)) (b : Code (Fin m)) : Enum.Tree (Letter r) :=
  ⟨P.checkLeaf b,Lottery.select a (fun i => row (Words.letter i)),move,P.checkLeaf_op b,
    select_op a (fun _ => row_op _),move_op⟩

theorem walk_state (u : P.T = action false) (a : Code (Letter r)) (b : Code (Fin m))
    (Y : Record) (v : Tape) (j n k : ℕ) (g : List (Letter r)) (t : Tape) :
    Nat.pair j n ∈ (P.walks a b).run k (state t Y g (walk P.T g v)) ↔
      t ∈ P.playEvent a b Y v j n k g := by
  induction k generalizing g t with
  | zero =>
    change Nat.pair j n ∈ P.checkLeaf b (state t Y g (walk P.T g v)) ↔ _
    simp only [checkLeaf,Enum.Tree.allRuns,Set.mem_ofPred_eq,Nat.unpair_pair,matchesBlock_state,
      trial_state,playEvent]
  | succ k ih =>
    rw [Enum.Tree.run]
    let x := state t Y g (walk P.T g v)
    change Nat.pair j n ∈ Lottery.select a (fun i => row (Words.letter i))
      (columns x (pack (fun i => (P.walks a b).run k (move i x)))) ↔ _
    unfold x
    rw [select_exact,row_pack,move_state,playEvent]
    rw [← u]
    exact ih (draw a t :: g) _
end
end RR.Process
