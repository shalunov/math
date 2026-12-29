import RR.Tower
import RR.Branch
import RR.Rate
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat)
open RR.Transport RR.Enum RR.Words RR.Generators
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open scoped Classical
namespace RR.Lottery
noncomputable section
variable {I J : Type} [Fintype I]

def sees (c : Code J) (j : J) (X : Record) :=
  ∀ i : Fin c.width, Nat.pair (Nat.pair 0 i.val) (c.read.symm j i).toNat ∈ X

theorem sees_test (c : Code J) (j : J) : Test (fun X _ => sees c j X) := by
  simpa only [Finset.mem_univ,true_implies,sees] using
    Slice.test_forall_fin Finset.univ (fun i X _ =>
      Nat.pair (Nat.pair 0 i.val) (c.read.symm j i).toNat ∈ X)
      (fun _ => test_mem fun _ => .const _)

theorem sees_exact (c : Code J) (j : J) (t : Tape) : sees c j (graph t) ↔ j = draw c t := by
  rw [draw,← c.read.symm_apply_eq]
  constructor
  · intro h
    exact funext fun i => Prediction.same_bit ((graph_pair _ _ _).mp (h i))
  intro h i
  exact (graph_pair _ _ _).mpr (congrArg Bool.toNat (congrFun h i))

def select [Fintype J] (c : Code J) (F : J → Record → Record) (X : Record) : Record :=
  {k | ∃ j, sees c j (row 0 (row 0 X)) ∧ k ∈ F j (row 1 X)}

theorem select_op [Fintype J] (c : Code J) {F : J → Record → Record}
    (h : ∀ j, Operator (F j)) : Operator (select c F) := by
  change Test (fun X k => ∃ j, sees c j (row 0 (row 0 X)) ∧ k ∈ F j (row 1 X))
  apply Test.congr (Slice.test_exists_fin Finset.univ
    (fun j X k => sees c j (row 0 (row 0 X)) ∧ k ∈ F j (row 1 X)) ?_)
  · simp
  intro j
  have e : Test (fun X _ => sees c j (row 0 (row 0 X))) :=
    Operator.comp (F:=fun X => { _k : ℕ | sees c j X }) (sees_test c j) ((row_op 0).comp (row_op 0))
  exact e.and ((h j).comp (row_op 1)).test

def perm (p : ℕ → ℕ) (X : Record) : Record :=
  {j | Nat.pair (p j.unpair.1) j.unpair.2 ∈ X}
theorem perm_op {p : ℕ → ℕ} (h : Num p) : Operator (perm p) :=
  test_mem fun O => .pair ((h O).comp .left) .right
theorem perm_graph (p : ℕ → ℕ) (t : Tape) : perm p (graph t) = graph (recode p t) := by
  ext j
  simp [perm,graph,tapeNat,recode]

def state (t : Tape) (Y : Record) (g : List I) (v : Tape) :=
  columns (graph t) (columns Y (columns {Words.code g} (graph v)))

theorem select_exact [Fintype J] (c : Code J) (F : J → Record → Record)
    (t : Tape) (Y : Record) (g : List I) (v : Tape) (A : Record) :
    select c F (columns (state t Y g v) A) = F (draw c t) A := by
  ext k
  simp [select,state,sees_exact]

def push (i : I) (X : Record) : Record :=
  {k | ∃ d, k = Nat.pair (letter i) d + 1 ∧ d ∈ X}
theorem push_op (i : I) : Operator (push i) := by
  change Test (fun X k => ∃ d, k = Nat.pair (letter i) d + 1 ∧ d ∈ X)
  apply test_ex
  exact (test_check fun _ => Check.eq .left (.sum (.pair (.const _) .right) (.const 1))).and
    (test_mem fun _ => .right)
theorem push_code (i : I) (g : List I) : push i {Words.code g} = {Words.code (i::g)} := by
  ext k
  simp [push,Words.code]

def bankOf (X : Record) := row 0 (row 1 X)
def wordOf (X : Record) := row 0 (row 1 (row 1 X))
def bitOf (X : Record) := row 1 (row 1 (row 1 X))

variable {r : ℕ}
def move (i : Letter r) (X : Record) :=
  columns (perm (Nat.pair (letter i+1)) (row 0 X))
    (columns (bankOf X) (columns (push i (wordOf X)) (perm (index false i) (bitOf X))))

theorem move_op (i : Letter r) : Operator (move i) := by
  have h : Num (Nat.pair (letter i+1)) := fun _ => .pair (.const _) .id
  exact ((perm_op h).comp (row_op 0)).cols (((row_op 0).comp (row_op 1)).cols
    (((push_op i).comp ((row_op 0).comp ((row_op 1).comp (row_op 1)))).cols
      ((perm_op (Compiler.prim (index_pr false i))).comp
        ((row_op 1).comp ((row_op 1).comp (row_op 1))))))

theorem move_state (i : Letter r) (t : Tape) (Y : Record) (g : List (Letter r)) (v : Tape) :
    move i (state t Y g v) = state (next t i) Y (i::g) (action false i v) := by
  simp only [move,bankOf,wordOf,bitOf,state,left_row,right_row,push_code,perm_graph]
  rfl

def leaf (X : Record) : Record := {k | ∃ d, d ∈ wordOf X ∧ Nat.pair d k ∈ bankOf X}
theorem leaf_op : Operator leaf := by
  change Test (fun X k => ∃ d, d ∈ wordOf X ∧ Nat.pair d k ∈ bankOf X)
  apply test_ex
  exact (((row_op 0).comp ((row_op 1).comp (row_op 1))).test.sub fun _ => .right).and
    (((row_op 0).comp (row_op 1)).test.sub fun _ => .pair .right .left)

theorem leaf_state (t : Tape) (Y : Record) (g : List I) (v : Tape) :
    leaf (state t Y g v) = {k | Nat.pair (Words.code g) k ∈ Y} := by
  ext k
  simp [leaf,state,wordOf,bankOf]
end
end RR.Lottery
