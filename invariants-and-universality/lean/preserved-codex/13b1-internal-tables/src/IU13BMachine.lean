import IU13BRowCheck
import IU13BGrid

/-! Pure numerical tests for lengths, prefixes, and labelled cylinders. -/
noncomputable section
namespace IU13B.Numeric
open IU13B.Tables
open scoped Classical

open Primrec

def len (i : ℕ) := (unpack i).length
def access (i n : ℕ) := wordRow (unpack i) n
def span (i : ℕ) := (Finset.range (len i)).sup (fun n => (access i n).1)

def Longer (i j : ℕ) : Prop :=
  len j ≤ len i ∧ ∀ n < len j, access i n = access j n

def result (i n x : ℕ) := valAt (access i n) (x % 2 ^ (access i n).1)

def Agrees (i j x y : ℕ) :=
  ∀ n < len i, n < len j ∨ result i n x = y % 2 ^ n

theorem len_number (s : Stem) : len (number s) = s.len := by
  simp [len,unpack_number,rows]

theorem access_number (s : Stem) (n : ℕ) (hn : n < s.len) :
    access (number s) n = row (s.pad n) := by rw [access,unpack_number,word_row s n hn]

theorem span_number (s : Stem) : span (number s) = limit s := by
  rw [span,len_number]
  refine Finset.sup_congr rfl fun i hi => ?_
  rw [access_number s i (Finset.mem_range.mp hi)]
  rfl

theorem longer_iff (s t : Stem) : Longer (number s) (number t) ↔ More s t := by
  rw [Longer,len_number,len_number]
  refine and_congr_right fun h => forall_congr' fun n => imp_congr_ctx Iff.rfl fun k => ?_
  rw [access_number s n (k.trans_le h),access_number t n k]
  exact row_inj.eq_iff

theorem result_number (s : Stem) (n x : ℕ) (k : n < s.len) :
    result (number s) n x = (s.pad n (sample x)).val := by
  rw [result,access_number s n k,← correct _ (sample x),lookup,mod_pack]
  rfl

theorem agrees_iff (s t : Stem) (x y : ℕ) :
    Agrees (number s) (number t) x y ↔ Fits s t (sample x) (sample y) := by
  rw [Agrees,len_number,len_number]
  constructor
  · intro a n lo hi i k
    have h := (a _ hi).resolve_left (Nat.not_lt.mpr lo)
    rw [result_number _ _ _ hi,← mod_pack] at h
    rw [Fin.ext h]
    exact pack_read _ _ _ k
  · intro f n hi
    rcases lt_or_ge n t.len with l | l
    · exact Or.inl l
    right
    rw [result_number _ _ _ hi,← mod_pack]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases k : i < n
    · exact (f n l hi i k).trans (pack_read _ _ _ k).symm
    · have p : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (le_of_not_gt k)
      rw [Nat.testBit_lt_two_pow ((s.pad n _).isLt.trans_le p),
        Nat.testBit_lt_two_pow ((pack _ _).isLt.trans_le p)]

theorem len_PR : Primrec len := list_length.comp unpack_PR

theorem access_PR : Primrec₂ access := wordPR.comp (unpack_PR.comp fst) snd

theorem span_PR : Primrec span := by
  have h : Primrec₂ (fun i : ℕ => fun p : ℕ × ℕ => max (access i p.1).1 p.2) :=
    nat_max.comp (fst.comp (access_PR.comp fst (fst.comp snd))) (snd.comp snd)
  refine (nat_rec' len_PR (Primrec.const 0) h).of_eq ?_
  intro i
  unfold span
  generalize len i = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one,Finset.sup_insert]
    exact congrArg (max (access i k).1) ih

theorem longer_PR : PrimrecRel Longer := by
  change PrimrecPred (fun z : ℕ × ℕ => len z.2 ≤ len z.1 ∧
    ∀ n < len z.2, access z.1 n = access z.2 n)
  apply PrimrecPred.and (nat_le.comp (len_PR.comp snd) (len_PR.comp fst))
  apply every (len_PR.comp snd)
  exact Primrec.eq.comp (access_PR.comp (fst.comp snd) fst) (access_PR.comp (snd.comp snd) fst)

theorem result_PR {α : Type} [Primcodable α] {i n x : α → ℕ}
    (hi : Primrec i) (hn : Primrec n) (hx : Primrec x) :
    Primrec fun w => result (i w) (n w) (x w) := by
  have h := access_PR.comp hi hn
  exact atPR.comp h (nat_mod.comp hx (twoPow.comp (fst.comp h)))

abbrev Args := (ℕ × ℕ) × ℕ × ℕ

def Accept (a : Args) :=
  Valid a.1.1 ∧ Valid a.1.2 ∧ a.2.1 < 2 ^ span a.1.1 ∧ a.2.2 < 2 ^ len a.1.1 ∧
    Agrees a.1.1 a.1.2 a.2.1 a.2.2

theorem accepts_PR : PrimrecPred Accept := by
  have i : Primrec (fun a : Args => a.1.1) := fst.comp fst
  have j : Primrec (fun a : Args => a.1.2) := snd.comp fst
  have x : Primrec (fun a : Args => a.2.1) := fst.comp snd
  have y : Primrec (fun a : Args => a.2.2) := snd.comp snd
  unfold Accept Agrees
  apply PrimrecPred.and (valid_PR.comp i)
  apply PrimrecPred.and (valid_PR.comp j)
  apply PrimrecPred.and (nat_lt.comp x (twoPow.comp (span_PR.comp i)))
  apply PrimrecPred.and (nat_lt.comp y (twoPow.comp (len_PR.comp i)))
  apply every (len_PR.comp i)
  exact (nat_lt.comp fst ((len_PR.comp j).comp snd)).or
    (Primrec.eq.comp (result_PR (i.comp snd) fst (x.comp snd))
      (nat_mod.comp (y.comp snd) (twoPow.comp fst)))

def split (n : ℕ) : Args := (n.unpair.1.unpair,n.unpair.2.unpair)

theorem split_PR : Primrec split :=
  (unpair.comp (fst.comp unpair)).pair (unpair.comp (snd.comp unpair))

theorem split_surj : Function.Surjective split := by
  rintro ⟨⟨i,j⟩,x,y⟩
  exact ⟨Nat.pair (Nat.pair i j) (Nat.pair x y),by simp [split]⟩

end IU13B.Numeric
