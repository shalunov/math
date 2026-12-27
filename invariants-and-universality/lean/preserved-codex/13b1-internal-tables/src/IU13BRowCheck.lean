import IU13BRows
import IU13BArithmetic

/-! Executable arithmetic predicates for the original list encoding. -/
noncomputable section
namespace IU13B.Numeric
open IU13B.Tables
open scoped Classical

open Primrec

variable {α : Type} [Primcodable α]

theorem every {l : α → ℕ} (hl : Primrec l) {p : α → ℕ → Prop}
    (hp : PrimrecPred fun x : ℕ × α => p x.2 x.1) :
    PrimrecPred fun a => ∀ i < l a, p a i := by
  have k : PrimrecRel (fun i a => p a i) := hp
  exact (k.forall_mem_list.comp (list_range.comp hl) Primrec.id).of_eq fun a => by simp

theorem someLt {l : α → ℕ} (hl : Primrec l) {p : α → ℕ → Prop}
    (hp : PrimrecPred fun x : ℕ × α => p x.2 x.1) :
    PrimrecPred fun a => ∃ i < l a, p a i := by
  have k : PrimrecRel (fun i a => p a i) := hp
  exact (k.exists_mem_list.comp (list_range.comp hl) Primrec.id).of_eq fun a => by simp

theorem twoPow : Primrec (fun n : ℕ => 2 ^ n) :=
  (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id

theorem atPR : Primrec₂ valAt :=
  option_getD.comp (list_getElem?.comp (snd.comp fst) snd) (Primrec.const 0)

theorem wordPR : Primrec₂ wordRow :=
  option_getD.comp (list_getElem?.comp fst snd) (Primrec.const (0,[]))

theorem canonPR : PrimrecRel Canon := by
  change PrimrecPred (fun x : ℕ × Row =>
    x.2.2.length = 2 ^ x.2.1 ∧ (∀ i < 2 ^ x.2.1, valAt x.2 i < 2 ^ x.1) ∧
      ∀ k < x.2.1, ∃ i < 2 ^ x.2.1, ∃ j < 2 ^ x.2.1, i % 2 ^ k = j % 2 ^ k ∧
        valAt x.2 i ≠ valAt x.2 j)
  apply PrimrecPred.and (Primrec.eq.comp (list_length.comp (snd.comp snd))
    (twoPow.comp (fst.comp snd)))
  apply PrimrecPred.and
  · apply every (twoPow.comp (fst.comp snd))
    exact nat_lt.comp (atPR.comp (snd.comp snd) fst) (twoPow.comp (fst.comp snd))
  apply every (fst.comp snd)
  apply someLt (twoPow.comp (fst.comp (snd.comp snd)))
  apply someLt (twoPow.comp (fst.comp (snd.comp (snd.comp snd))))
  have j : Primrec (fun x : ℕ × ℕ × ℕ × ℕ × Row => x.1) := fst
  have i : Primrec (fun x : ℕ × ℕ × ℕ × ℕ × Row => x.2.1) := fst.comp snd
  have k := twoPow.comp (show Primrec (fun x : ℕ × ℕ × ℕ × ℕ × Row => x.2.2.1)
    from fst.comp (snd.comp snd))
  have r : Primrec (fun x : ℕ × ℕ × ℕ × ℕ × Row => x.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp snd))
  exact (Primrec.eq.comp (nat_mod.comp i k) (nat_mod.comp j k)).and
    (Primrec.eq.comp (atPR.comp r i) (atPR.comp r j)).not

theorem wordOK_PR : PrimrecPred WordOK := by
  unfold WordOK
  apply every list_length
  exact canonPR.comp fst (wordPR.comp snd fst)

def unpack (n : ℕ) : List Row := (Encodable.decode n).getD []
def Valid (n : ℕ) := Encodable.encode (unpack n) = n ∧ WordOK (unpack n)

theorem unpack_PR : Primrec unpack :=
  option_getD.comp Primrec.decode (Primrec.const [])

theorem valid_PR : PrimrecPred Valid :=
  (Primrec.eq.comp (Primrec.encode.comp unpack_PR) Primrec.id).and (wordOK_PR.comp unpack_PR)

theorem unpack_number (s : Stem) : unpack (number s) = rows s := by
  rw [unpack,Tables.decode]
  rfl

theorem valid_number (s : Stem) : Valid (number s) := by
  rw [Valid,unpack_number]
  exact ⟨rfl,word_ok s⟩

theorem valid_iff (i : ℕ) : Valid i ↔ ∃ s, number s = i := by
  constructor
  · rintro ⟨e,h⟩
    exact ⟨stem h, (congrArg Encodable.encode (stem_rows h)).trans e⟩
  · rintro ⟨s,rfl⟩
    exact valid_number s

end IU13B.Numeric
