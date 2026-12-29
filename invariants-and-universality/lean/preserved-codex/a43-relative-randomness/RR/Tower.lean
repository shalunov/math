import RR.Words
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Transport RR.Words
namespace RR.Enum
noncomputable section
open scoped Classical

theorem Operator.test {F : Record → Record} (a : Operator F) : Test (fun X k => k ∈ F X) := a
theorem Operator.cols {F G : Record → Record} (a : Operator F) (b : Operator G) :
    Operator (fun X => columns (F X) (G X)) :=
  ((test_check (fun _ => Check.eq .left (.const 0))).and (a.test.sub fun _ => .right)).or
    ((test_check (fun _ => Check.eq .left (.const 1))).and (b.test.sub fun _ => .right))

def row (n : ℕ) (X : Record) := {k | Nat.pair n k ∈ X}
theorem row_op (n : ℕ) : Operator (row n) := test_mem (fun _ => .pair (.const n) .id)
@[simp] theorem left_row (X Y) : row 0 (columns X Y) = X := Set.ext (col_zero X Y)
@[simp] theorem right_row (X Y) : row 1 (columns X Y) = Y := Set.ext (col_one X Y)

variable {I : Type} [Fintype I]
def pack (A : I → Record) : Record := {p | ∃ i, p.unpair.1 = letter i ∧ p.unpair.2 ∈ A i}
@[simp] theorem row_pack (A : I → Record) (i : I) : row (letter i) (pack A) = A i := by
  ext j
  simp [row,pack,letter_eq]

theorem pack_op {A : I → Record → Record} (h : ∀ i, Operator (A i)) :
    Operator (fun X => pack (fun i => A i X)) := by
  change Test (fun X p => ∃ i, p.unpair.1 = letter i ∧ p.unpair.2 ∈ A i X)
  simpa only [Finset.mem_univ,true_and] using
    Slice.test_exists_fin Finset.univ
      (fun i X (p : ℕ) => p.unpair.1 = letter i ∧ p.unpair.2 ∈ A i X)
      (fun i => (test_check (fun _ => Check.eq .left (.const _))).and
        ((h i).test.sub fun _ => .right))

/-- Finite branching recursion. A child can be run on a different positive
transformation of the current input. The depth is a numerical argument. -/
structure Tree (I : Type) where
  L : Record → Record
  K : Record → Record
  S : I → Record → Record
  leaf : Operator L
  node : Operator K
  move : ∀ i, Operator (S i)

namespace Tree
variable (a : Tree I)
def run : ℕ → Record → Record
  | 0, X => a.L X
  | n+1, X => a.K (columns X (pack (fun i => run n (a.S i X))))

theorem run_op (n : ℕ) : Operator (a.run n) := by
  induction n with
  | zero => exact a.leaf
  | succ n ih =>
    have o : Operator (fun X => X) := test_mem fun _ => .id
    exact a.node.comp (o.cols (pack_op (A:=fun i X => a.run n (a.S i X))
      fun i => ih.comp (a.move i)))

def branch (R : Record) (p : ℕ) (i : I) :=
  Words.read R (idx p - 1) (a.S i (mask (arg p)))
def grow (R : Record) : Record := {p | (idx p = 0 ∧ out p ∈ a.L (mask (arg p))) ∨
  (idx p ≠ 0 ∧ out p ∈ a.K (columns (mask (arg p)) (pack (a.branch R p))))}

theorem grow_op : Operator a.grow := by
  change Test (fun R p => (idx p = 0 ∧ out p ∈ a.L (mask (arg p))) ∨
    (idx p ≠ 0 ∧ out p ∈ a.K (columns (mask (arg p)) (pack (a.branch R p)))))
  apply Test.or
  · apply Test.and (test_check fun _ => Check.eq .left (.const 0))
    apply a.leaf.query (P:=fun _ p j => j ∈ mask (arg p)) (fun _ => projR .right)
    exact test_check fun _ => bit (projL (projR .left)) .right
  apply Test.and (test_check fun _ => (Check.eq .left (.const 0)).not)
  apply a.node.query (P:=fun R p j => j ∈ columns (mask (arg p)) (pack (a.branch R p)))
    (fun _ => projR .right)
  simp only [columns,Set.mem_ofPred_eq,pack]
  apply Test.or (test_check fun _ => (Check.eq (projL .right) (.const 0)).and
    (bit (projL (projR .left)) (projR .right)))
  apply Test.and (test_check fun _ => Check.eq (projL .right) (.const 1))
  apply Test.congr (Slice.test_exists_fin Finset.univ
    (fun i R p => p.unpair.2.unpair.2.unpair.1 = letter i ∧
      p.unpair.2.unpair.2.unpair.2 ∈ a.branch R p.unpair.1 i) ?_)
  · simp
  intro i
  apply Test.and (test_check fun _ => Check.eq (projL (projR .right)) (.const _))
  simp only [branch,Words.read,Set.mem_ofPred_eq,Set.subset_def]
  apply test_ex
  apply Test.and (test_mem fun _ =>
    .pair (.diff (projL (projL .left)) (.const 1)) (.pair .right (projR (projR (projR .left)))))
  apply Test.small _ (fun _ => .right)
  apply (a.move i).query (P:=fun _ p j => j ∈ mask (arg p.unpair.1.unpair.1.unpair.1))
    (fun _ => .right)
  exact test_check fun _ => bit (projL (projR (projL (projL (projL .left))))) .right

theorem table (n d k : ℕ) : triple n d k ∈ closure a.grow ↔ k ∈ a.run n (mask d) := by
  induction n generalizing d k with
  | zero =>
    rw [← closure_fixed a.grow_op]
    simp [grow,idx,triple,arg,out,run]
  | succ n ih =>
    have h (i : I) : a.branch (closure a.grow) (triple (n+1) d k) i =
        a.run n (a.S i (mask d)) := by
      simp only [branch,idx,arg,triple,Nat.unpair_pair,Nat.add_sub_cancel]
      exact read_exact (a.run_op n) ih _
    rw [← closure_fixed a.grow_op]
    have e := funext h
    simp only [grow,Set.mem_ofPred_eq,e]
    simp [idx,arg,out,triple,run]

def allRuns (X : Record) : Record := {p | p.unpair.2 ∈ a.run p.unpair.1 X}
theorem all_op : Operator a.allRuns := by
  have e (p : ℕ) (X : Record) : a.run p.unpair.1 X =
      Words.read (closure a.grow) p.unpair.1 X := (read_exact (a.run_op _) (a.table _) _).symm
  change Test (fun X p => p.unpair.2 ∈ a.run p.unpair.1 X)
  simp only [e,Words.read,Set.mem_ofPred_eq,Set.subset_def]
  apply test_ex
  apply Test.and ((closure_test a.grow_op).sub fun _ =>
    .pair (projL .left) (.pair .right (projR .left)))
  apply Test.small _ (fun _ => .right)
  exact test_mem fun _ => .right
end Tree
end
end RR.Enum
