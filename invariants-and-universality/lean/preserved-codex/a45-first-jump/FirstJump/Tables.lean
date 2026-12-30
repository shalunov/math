import FirstJump.Observations
import RR.Closure
import RR.Approximation

/-! Explicit effective numbering of every finite selector, including blanks. -/
open Set
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Enum RR.Transport
namespace FirstJump.Observations
noncomputable section
open scoped Classical

private theorem bits_cover {l : ℕ} (w : Word l) : ∃ n < 2^l, bits l n.testBit = w := by
  let t (i : ℕ) := if h : i < l then w ⟨i,h⟩ else false
  obtain ⟨n,b,h⟩ := bit_cover t l
  exact ⟨n,b,funext fun i => (h _ i.isLt).trans (dite_eq_left i.isLt)⟩

def wordCode {l : ℕ} (w : Word l) := (bits_cover w).choose

theorem wordCode_spec {l : ℕ} (w : Word l) :
    wordCode w < 2^l ∧ bits l (wordCode w).testBit = w :=
  (bits_cover w).choose_spec

theorem wordCode_unique {l n : ℕ} {w : Word l} (hn : n < 2^l)
    (e : bits l n.testBit = w) : wordCode w = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < l
  · exact congrFun ((wordCode_spec w).2.trans e.symm) ⟨i,hi⟩
  have le := Nat.pow_le_pow_right (n:=2) (by decide) (le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow ((wordCode_spec w).1.trans_le le),Nat.testBit_lt_two_pow (hn.trans_le le)]

def decodeEntry (k : ℕ) : ℕ → Option (Word k)
  | 0 => none
  | n+1 => some (bits k n.testBit)

def encodeEntry {k : ℕ} : Option (Word k) → ℕ
  | none => 0
  | some w => wordCode w + 1

theorem entry_roundtrip {k : ℕ} (w : Option (Word k)) : decodeEntry k (encodeEntry w) = w := by
  cases w with
  | none => rfl
  | some w => exact congrArg some (wordCode_spec w).2

def fromTable (k l d : ℕ) : Selector where
  k := k
  l := l
  table w := decodeEntry _ (seq d (wordCode w))

def tableAt (d : ℕ) : Selector :=
  fromTable d.unpair.1 d.unpair.2.unpair.1 d.unpair.2.unpair.2

private theorem seq_encode (f : ℕ → ℕ) (n : ℕ) : ∃ d, ∀ i < n, seq d i = f i := by
  induction n generalizing f with
  | zero => exact ⟨0,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    obtain ⟨d,h⟩ := ih (fun i => f (i+1))
    refine ⟨Nat.pair (f 0) d,fun i hi => ?_⟩
    cases i with
    | zero => simp
    | succ i => simpa using h i (Nat.lt_of_succ_lt_succ hi)

theorem tableAt_surjective : Function.Surjective tableAt := by
  rintro ⟨k,l,t⟩
  obtain ⟨d,h⟩ := seq_encode (fun n : ℕ => encodeEntry (t (bits l n.testBit))) (2^l)
  refine ⟨Nat.pair k (Nat.pair l d),?_⟩
  simp only [tableAt,Nat.unpair_pair]
  unfold fromTable
  congr 1
  funext w
  rw [h _ (wordCode_spec w).1,(wordCode_spec w).2,entry_roundtrip]

def prefixEvidence (X : Record) (a l : ℕ) : Prop :=
  ∀ i < l, Nat.pair i (tapeNat a.testBit i) ∈ X

theorem prefix_exact (r : Tape) (a l : ℕ) :
    prefixEvidence (graph r) a l ↔ bits l a.testBit = bits l r := by
  simp only [prefixEvidence,graph_pair]
  exact ⟨fun h => funext fun i => RR.Prediction.same_bit (h _ i.isLt),
    fun h i hi => congrArg Bool.toNat (congrFun h ⟨i,hi⟩)⟩

theorem prefix_test {F : Record → Record} (h : Operator F) {a l : ℕ → ℕ}
    (ha : Num a) (hl : Num l) : Test (fun X i => prefixEvidence (F X) (a i) (l i)) := by
  have u : Test (fun X j => j ∈ F X) := h
  unfold prefixEvidence
  apply test_all hl
  exact u.sub fun O => .pair .right (digit_r ((ha O).comp .left) .right)

def chooses (R U : Record) (d : ℕ) : Prop :=
  ∃ b m : ℕ, b < 2^d.unpair.2.unpair.1 ∧
    seq d.unpair.2.unpair.2 b = m+1 ∧ prefixEvidence R b d.unpair.2.unpair.1 ∧
    prefixEvidence U m d.unpair.1

theorem chooses_iff (r u : Tape) (d : ℕ) :
    chooses (graph r) (graph u) d ↔ u ∈ selected (tableAt d) r := by
  simp only [chooses,prefix_exact,selected,cell,Selector.read,tableAt,fromTable,mem_ofPred_eq]
  constructor
  · rintro ⟨b,m,h,g,e,t⟩
    rw [wordCode_unique h e,g,decodeEntry,t]
  intro h
  let w := bits d.unpair.2.unpair.1 r
  refine ⟨wordCode w,?_⟩
  cases he : seq d.unpair.2.unpair.2 (wordCode w) with
  | zero =>
    unfold w at he
    rw [he,decodeEntry] at h
    contradiction
  | succ m =>
    unfold w at he
    rw [he,decodeEntry] at h
    exact ⟨m,(wordCode_spec w).1,rfl,(wordCode_spec w).2,Option.some.inj h⟩

theorem chooses_test {R U : Record → Record} (hr : Operator R) (hu : Operator U) :
    Test (fun X d => chooses (R X) (U X) d) := by
  unfold chooses
  apply test_ex
  apply test_ex
  apply Test.and (test_check fun _ =>
    Check.lt (projR .left) (twoPow (projL (projR (projL .left)))))
  apply Test.and (test_check fun O =>
    Check.eq (seq_num (fun _ => projR (projR (projL .left))) (fun _ => projR .left) O)
      (.sum .right (.const 1)))
  exact (prefix_test hr (fun _ => projR .left) (fun _ => projL (projR (projL .left)))).and
    (prefix_test hu (fun _ => .right) (fun _ => projL (projL .left)))

end
end FirstJump.Observations
