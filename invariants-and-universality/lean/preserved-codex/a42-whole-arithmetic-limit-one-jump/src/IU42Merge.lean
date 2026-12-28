/-
Finite choice, part I. Relative least search over a total predicate and
a parallel merge that preserves an entire compatible column.
-/
import IU42Jump

set_option autoImplicit false
noncomputable section
namespace ComputableIn
variable {α β : Type} [Primcodable α] [Primcodable β] {O : Set (ℕ →. ℕ)}

theorem cond {b : α → Bool} {p q : α → β} (hb : ComputableIn O b)
    (hp : ComputableIn O p) (hq : ComputableIn O q) :
    ComputableIn O fun x => bif b x then p x else q x := by
  have h := (Primrec.cond (Primrec.fst (β := β × β) (α := Bool))
    (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).computableIn.comp (hb.pair (hp.pair hq))
  exact h

theorem least {p : α → ℕ → Bool} (hp : ComputableIn₂ O p) (ht : ∀ x, ∃ i, p x i = true) :
    ComputableIn O fun x => Nat.find (ht x) := by
  have hu := RecursiveIn.rfind (O := O) (p := fun x n => Part.some (p x n)) hp.recursiveIn₂
  apply hu.of_eq
  intro x
  apply Part.eq_some_iff.mpr
  apply Nat.mem_rfind.mpr
  exact ⟨Part.mem_some_iff.mpr (Nat.find_spec (ht x)).symm,
    fun {j} hj => Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (ht x) hj)).symm⟩

end ComputableIn

namespace IUA42

def Correct (x y : Tape) (n p : ℕ) : Prop :=
  ∀ j ≤ n, Serves y p (j+1) (iter j x)

def Conflict (y : Tape) (p q j : ℕ) : Prop :=
  ∃ k v w, v ∈ phi y p (Nat.pair j k) ∧ w ∈ phi y q (Nat.pair j k) ∧ v ≠ w

def mergeTest (z : ℕ × ℕ × List ℕ) :=
  sim z.1.unpair.1 z.2.1 z.2.2 <|> sim z.1.unpair.2 z.2.1 z.2.2

theorem mergeTest_pr : Primrec mergeTest :=
  Primrec.option_orElse.comp
    (sim_comp (Primrec.fst.comp (Primrec.unpair.comp .fst)) (Primrec.fst.comp .snd)
      (Primrec.snd.comp .snd))
    (sim_comp (Primrec.snd.comp (Primrec.unpair.comp .fst)) (Primrec.fst.comp .snd)
      (Primrec.snd.comp .snd))

def merge (p q : ℕ) : ℕ := Nat.pair (fixed mergeTest_pr) (Nat.pair p q)
theorem merge_pr : Primrec₂ merge :=
  (Primrec₂.natPair.comp (.const _) (Primrec₂.natPair.comp .fst .snd)).to₂

theorem merge_dom {y : Tape} {p q i v : ℕ} (h : v ∈ phi y p i ∨ v ∈ phi y q i) :
    (phi y (merge p q) i).Dom := by
  apply ((fixed_ok mergeTest_pr).dom y (Nat.pair p q) i).mpr
  simp only [mergeTest,Nat.unpair_pair]
  rcases h with h|h
  · obtain ⟨k,hk⟩ := (sim_iff y p i v).mp h
    exact ⟨k,v,by rw [hk]; rfl⟩
  · obtain ⟨k,hk⟩ := (sim_iff y q i v).mp h
    refine ⟨k,?_⟩
    rw [hk]
    cases he : sim p i (pref y k) <;> exact ⟨_,rfl⟩

theorem merge_from {y : Tape} {p q i v : ℕ} (h : v ∈ phi y (merge p q) i) :
    v ∈ phi y p i ∨ v ∈ phi y q i := by
  obtain ⟨k,hk⟩ := (fixed_ok mergeTest_pr).sound (d := Nat.pair p q) h
  simp only [mergeTest,Nat.unpair_pair] at hk
  cases he : sim p i (pref y k) with
  | none =>
    rw [he] at hk
    exact Or.inr ((sim_tracks y q i).sound hk)
  | some u =>
    rw [he] at hk
    exact Or.inl ((sim_tracks y p i).sound (he.trans hk))

theorem merge_column {x y : Tape} {p q j : ℕ} (h : Serves y p (j+1) x ∨ Serves y q (j+1) x)
    (hno : ¬ Conflict y p q j) : Serves y (merge p q) (j+1) x := by
  intro k
  rw [slot_succ]
  have hk : (x k).toNat ∈ phi y p (Nat.pair j k) ∨ (x k).toNat ∈ phi y q (Nat.pair j k) :=
    h.imp (fun hp => by simpa using hp k) (fun hq => by simpa using hq k)
  obtain ⟨u,hu⟩ := Part.dom_iff_mem.mp (merge_dom hk)
  have he : (x k).toNat = u := by
    rcases hk with hp|hq <;> rcases merge_from hu with hpu|hqu
    · exact Part.mem_unique hp hpu
    · exact Classical.byContradiction (fun h' => hno ⟨k,_,_,hp,hqu,h'⟩)
    · exact Classical.byContradiction (fun h' => hno ⟨k,_,_,hpu,hq,Ne.symm h'⟩)
    · exact Part.mem_unique hq hqu
  exact he.symm ▸ hu

end IUA42
