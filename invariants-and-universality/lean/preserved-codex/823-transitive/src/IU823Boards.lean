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

namespace Boards
-- The first component of a board is the raw move history and the second
-- is the concatenation. Both are numerical words, with unbounded length.
def fill (x : Tape) (a b : ℕ) : ℕ :=
  tab (size b - size a) (fun j =>
    (Bool.xor (x (size a+j)) (bitsOf b (size a+j))).toNat)
def move (x : Tape) (a b : ℕ) := Nat.pair (fill x a.unpair.2 b.unpair.2) 0
def reply (s : Baire) (x : Tape) (a b : ℕ) := s (push a.unpair.1 (move x a b))
def drive (s : Baire) (x : Tape) (a b : ℕ) :=
  Nat.pair (push (push a.unpair.1 (move x a b)) (reply s x a b))
    (cat (cat a.unpair.2 (block (move x a b))) (block (reply s x a b)))

def round (s : Baire) (x : Tape) (u : ℕ) :=
  let l := drive s x u.unpair.1 u.unpair.2
  Nat.pair l (drive s x u.unpair.2 l)
def state (s : Baire) (x : Tape) (n : ℕ) :=
  loop n (Nat.pair (Nat.pair 0 0) (Nat.pair 0 0)) (fun _ u => round s x u)

def L (s : Baire) (x : Tape) (n : ℕ) := (state s x n).unpair.1
def Rb (s : Baire) (x : Tape) (n : ℕ) := (state s x n).unpair.2
def record (a : Baire) (n : ℕ) := (a n).unpair.1
def words (a : Baire) (n : ℕ) := (a n).unpair.2
def finished (a : Baire) := run (record a)

variable (s : Baire) (x : Tape)
@[simp] theorem L_zero : L s x 0 = Nat.pair 0 0 := by
  simp only [L,state,loop_zero,Nat.unpair_pair]
@[simp] theorem R_zero : Rb s x 0 = Nat.pair 0 0 := by
  simp only [Rb,state,loop_zero,Nat.unpair_pair]
theorem L_step (n : ℕ) : L s x (n+1) = drive s x (L s x n) (Rb s x n) := by
  unfold L Rb state; rw [loop_succ]; simp only [round,Nat.unpair_pair]
theorem R_step (n : ℕ) : Rb s x (n+1) = drive s x (Rb s x n) (L s x (n+1)) := by
  rw [L_step]; unfold Rb L state; rw [loop_succ]; simp only [round,Nat.unpair_pair]

theorem board_spec (a b : Baire) (h0 : a 0 = Nat.pair 0 0)
    (hs : ∀ n, a (n+1) = drive s x (a n) (b n)) :
    Follows s 1 (finished a) ∧
    ∀ n, concat (finished a) (n+n) = words a n := by
  have t : Rounds (record a) (fun n => move x (a n) (b n))
      (fun n => reply s x (a n) (b n)) := by
    constructor
    · simp only [record,h0,Nat.unpair_pair]
    · intro n
      simp only [record,hs,drive,Nat.unpair_pair]
  refine ⟨t.followII (fun _ => rfl),fun n => ?_⟩
  unfold finished
  induction n with
  | zero => simp only [Nat.zero_add,concat_zero,words,h0,Nat.unpair_pair]
  | succ n ih =>
    rw [t.word,ih]; unfold words; rw [hs]; simp only [drive,Nat.unpair_pair]

theorem left_spec : Follows s 1 (finished (L s x)) ∧
    ∀ n, concat (finished (L s x)) (n+n) = words (L s x) n :=
  board_spec s x _ (Rb s x) (L_zero _ _) (L_step _ _)
theorem right_spec : Follows s 1 (finished (Rb s x)) ∧
    ∀ n, concat (finished (Rb s x)) (n+n) = words (Rb s x) n :=
  board_spec s x _ (fun n => L s x (n+1)) (R_zero _ _) (R_step _ _)

def Sync (a b : ℕ) : Prop :=
  size a.unpair.2 ≤ size b.unpair.2 ∧
  ∀ i < size a.unpair.2, Bool.xor (bitsOf a.unpair.2 i) (bitsOf b.unpair.2 i) = x i

theorem aligned (a b : ℕ) (hab : Sync x a b) : Sync x b (drive s x a b) ∧
    size b.unpair.2 < size (drive s x a b).unpair.2 := by
  let A := a.unpair.2
  let B := b.unpair.2
  let w := block (move x a b)
  have small : size A ≤ size B := hab.1
  have fill_eq (h : size A < size B) : w = fill x A B := by
    have hp : 0 < size (fill x A B) := by rw [fill,size_tab]; omega
    exact block_send hp false
  have covers : size B ≤ size A + size w := by
    by_cases e : size A < size B
    · rw [fill_eq e,fill,size_tab]; omega
    · omega
  have step := block_pos (reply s x a b)
  have eq : (drive s x a b).unpair.2 = cat (cat A w) (block (reply s x a b)) := by
    unfold drive; rw [Nat.unpair_pair]
  have grow : size B < size (drive s x a b).unpair.2 := by
    rw [eq,size_cat,size_cat]; omega
  refine ⟨⟨grow.le,fun i hi => ?_⟩,grow⟩
  change i < size B at hi
  change Bool.xor (bitsOf B i) (bitsOf (drive s x a b).unpair.2 i) = _
  rw [eq]
  have e : bitsOf (cat (cat A w) (block (reply s x a b))) i = bitsOf (cat A w) i :=
    congrArg digit (get_cat_lt (by rw [size_cat]; omega))
  rw [e]
  by_cases h : i < size A
  · rw [show bitsOf (cat A w) i = bitsOf A i from congrArg digit (get_cat_lt h),Bool.xor_comm]
    exact hab.2 _ h
  · have hw := fill_eq (by omega)
    have e' : bitsOf (cat A w) i = Bool.xor (x i) (bitsOf B i) := by
      unfold bitsOf
      rw [get_cat_ge (by omega) (by omega),hw,fill,get_tab _ (by omega),digit_bool,
        show size A + (i-size A) = i by omega]
      rfl
    rw [e']; cases x i <;> cases bitsOf B i <;> rfl

theorem sync (n : ℕ) : Sync x (L s x n) (Rb s x n) := by
  induction n with
  | zero => simp [Sync]
  | succ n ih =>
    rw [R_step]
    apply (aligned s x _ _ _).1
    rw [L_step]
    exact (aligned s x _ _ ih).1

theorem xor_exact (i : ℕ) :
    Bool.xor (input (finished (L s x)) i) (input (finished (Rb s x)) i) = x i := by
  let n := i+1
  have hi (p : Baire) : i < size (concat p (n+n)) :=
    lt_of_lt_of_le (by unfold n; omega) (concat_ge p _)
  have h := hi (finished (L s x))
  rw [(left_spec s x).2] at h
  rw [input_get _ _ _ (hi _),input_get _ _ _ (hi _),(left_spec s x).2,(right_spec s x).2]
  exact (sync s x n).2 _ h
end Boards
end IU823
