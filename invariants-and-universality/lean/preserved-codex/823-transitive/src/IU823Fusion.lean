import IU823Play
open ZFSet (pair)
open IU1082 (nat)
noncomputable section
namespace IU823
universe u v w
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β}
variable {n m : α → ℕ}
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
set_option maxHeartbeats 260000
set_option maxRecDepth 2048
universe k
variable {δ : Type k} {o f g h : δ → Baire}


namespace Fusion

-- A task specifies the entire finite history through the current I move,
-- the length of the word so far, and the next bit requested of II.
def idx (H k : ℕ) (b : Bool) := Nat.pair H (Nat.pair k b.toNat)
def pad (q k : ℕ) := tab (size (push q 0)-k) (fun i => get (push q 0) (k+i))
def grow (s : Baire) (t q : ℕ) :=
  let z := t.unpair.2
  cat (push q 0) (block (s (push t.unpair.1 (send (pad q z.unpair.1) (digit z.unpair.2)))))
def pool (s : Baire) (t : ℕ) := loop t (block (s 0)) (grow s)
def common (s : Baire) : Tape := fun i => bitsOf (pool s (i+1)) i
def move (s : Baire) (H k : ℕ) (b : Bool) := send (pad (pool s (idx H k b)) k) b

variable (s : Baire)
theorem delay (H k : ℕ) (b : Bool) : k ≤ idx H k b :=
  (Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _)

theorem pool_next (H k : ℕ) (b : Bool) :
    pool s (idx H k b + 1) =
    cat (push (pool s (idx H k b)) 0) (block (s (push H (move s H k b)))) := by
  unfold pool move
  rw [loop_succ]
  simp only [grow,idx,Nat.unpair_pair,digit_bool,pool]

theorem progress (t : ℕ) : t ≤ size (pool s t) := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    change t+1 ≤ size (grow s t (pool s t))
    unfold grow
    simp only [size_cat,size_push]
    omega

theorem monotone {t u : ℕ} (e : t ≤ u) : Pre (pool s t) (pool s u) := by
  induction e with
  | refl => exact Pre.refl _
  | step h ih =>
    refine ih.trans ?_
    change Pre (pool s _) (grow s _ (pool s _))
    refine Pre.trans (b:=push (pool s _) 0) ?_ (Pre.cat _ _)
    exact ⟨by simp,fun i hi => (get_push_lt _ _ hi).symm⟩

theorem common_get {t i : ℕ} (hi : i < size (pool s t)) :
    common s i = bitsOf (pool s t) i := by
  unfold common bitsOf
  apply congrArg digit
  rcases le_total t (i+1) with h|h
  · exact ((monotone s h).2 i hi).symm
  · exact (monotone s h).2 i ((Nat.lt_succ_self _).trans_le (progress s _))

-- Numerical words can have unused trailing fields. Agreement is extensional.
def Same (p q : ℕ) := size p = size q ∧ Pre p q

theorem sameCat {p q : ℕ} (e : Same p q) (r : ℕ) : Same (cat p r) (cat q r) := by
  have eq : size (cat p r) = size (cat q r) := by rw [size_cat,size_cat,e.1]
  refine ⟨eq,eq.le,fun i hi => ?_⟩
  rw [size_cat] at hi
  by_cases h : i < size p
  · rw [get_cat_lt h,get_cat_lt (h.trans_eq e.1),e.2.2 i h]
  · rw [get_cat_ge (le_of_not_gt h) hi,
      get_cat_ge (a:=q) (b:=r) (by rw [← e.1]; omega) (by rw [← e.1]; exact hi),e.1]

theorem pad_exact {p q : ℕ} (e : Pre p q) : Same (cat p (pad q (size p))) (push q 0) := by
  have le := e.1
  have eq : size (cat p (pad q (size p))) = size (push q 0) := by
    rw [size_cat,pad,size_tab,size_push]; omega
  refine ⟨eq,eq.le,fun i hi => ?_⟩
  by_cases h : i < size p
  · rw [get_cat_lt h,e.2 i h,get_push_lt _ _ (h.trans_le le)]
  · have hi' := hi.trans_eq eq
    rw [size_cat] at hi
    rw [get_cat_ge (le_of_not_gt h) hi, pad, get_tab _ (by omega),
      Nat.add_sub_of_le (le_of_not_gt h)]

theorem complete {p H k : ℕ} {b : Bool} (eq : size p = k)
    (e : Pre p (pool s k)) :
    Same (cat (cat p (block (move s H k b))) (block (s (push H (move s H k b)))))
      (pool s (idx H k b + 1)) := by
  have u := delay H k b
  have le := u.trans (progress s _)
  have hp : 0 < size (pad (pool s (idx H k b)) k) := by
    rw [pad,size_tab,size_push]; omega
  have hb : block (move s H k b) = pad (pool s (idx H k b)) k := block_send hp b
  rw [pool_next, hb]
  apply sameCat
  simpa only [eq] using pad_exact (e.trans (monotone s u))

end Fusion
end IU823
