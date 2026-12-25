import Copies
import TrailMap
import Labels

/-! Fixed-depth comparison by rooted trees. A trail reads newest entry first.
At each parent the color chooses an earlier depth. Each possible new element
has infinitely many copies. Trails which fail to decrease have no atomic
labels, giving a common countable carrier at every depth, including zero. -/
namespace SingleRows
open FirstOrder
variable {L : Language.{0,0}} {M N : L.Structure ℕ} {ξ : Ordinal.{0}} {d : ℕ → Ordinal.{0}}

def level (ξ : Ordinal.{0}) (d : ℕ → Ordinal.{0}) : Trail ℕ → Ordinal.{0}
  | [] => ξ
  | (i,_) :: _ => d i

def active (ξ : Ordinal.{0}) (d : ℕ → Ordinal.{0}) : Trail ℕ → Prop
  | [] => True
  | (i,_) :: s => active ξ d s ∧ d i < level ξ d s

def entries (s : Trail ℕ) := s.map fun p => p.2.1

def paired (s t : Trail ℕ) : Node := (entries s).zip (entries t)

def colors (ξ : Ordinal.{0}) (d : ℕ → Ordinal.{0}) (M : L.Structure ℕ)
    (s : Trail ℕ) (j : Test L) : Prop := active ξ d s ∧ label M (entries s) j

private theorem labels_match {s t : Trail ℕ} (len : s.length = t.length) :
    Atomic M N (paired s t) ↔ ∀ j, label M (entries s) j ↔ label N (entries t) j := by
  have eq : (entries s).length = (entries t).length := by simp [entries,len]
  rw [label_iff, paired, List.map_fst_zip eq.le, List.map_snd_zip eq.ge]

private theorem positions {e : Trail ℕ ≃ Trail ℕ} (r : e [] = [])
    (ed : ∀ i s t, Edge i s t ↔ Edge i (e s) (e t)) (ξ : Ordinal.{0}) (d : ℕ → Ordinal.{0})
    (s : Trail ℕ) : s.length = (e s).length ∧ (active ξ d s ↔ active ξ d (e s)) ∧
      level ξ d s = level ξ d (e s) := by
  induction s with
  | nil => simp [r]
  | cons q s ih =>
    obtain ⟨i,p⟩ := q
    obtain ⟨q,hq⟩ := (ed i s ((i,p)::s)).mp ⟨p,rfl⟩
    rw [hq]
    exact ⟨congrArg Nat.succ ih.1,and_congr ih.2.1 (iff_of_eq (congrArg (d i < ·) ih.2.2)),rfl⟩

private theorem local_match (M N : L.Structure ℕ) (ξ : Ordinal.{0}) (d : ℕ → Ordinal.{0})
    (s t : Trail ℕ) (i : ℕ) :
    ∃ k : (ℕ × ℕ) ≃ (ℕ × ℕ), Agree M N (level ξ d s) (paired s t) →
      d i < level ξ d s → ∀ p, Agree M N (d i) ((p.1,(k p).1) :: paired s t) := by
  by_cases h : Agree M N (level ξ d s) (paired s t) ∧ d i < level ξ d s
  · obtain ⟨k,hk⟩ := h.1.copies h.2
    exact ⟨k,fun _ _ => hk⟩
  · exact ⟨Equiv.refl _,fun a b => (h ⟨a,b⟩).elim⟩

private def translate (k : Trail ℕ → Trail ℕ → ℕ → ((ℕ × ℕ) ≃ (ℕ × ℕ))) :
    Trail ℕ → Trail ℕ
  | [] => []
  | (i,p) :: s => (i,k s (translate k s) i p) :: translate k s

theorem Agree.unfold (h : Agree M N ξ []) (d : ℕ → Ordinal.{0}) :
    TreeIso (colors ξ d M) (colors ξ d N) := by
  choose k hk using local_match M N ξ d
  let g := fun s => k s (translate k s)
  let e := trailMap g
  have tr (s : Trail ℕ) : e s = translate k s := by
    induction s with
    | nil => rfl
    | cons q s ih =>
      obtain ⟨i,p⟩ := q
      change (i,g s i p) :: e s = (i,g s i p) :: translate k s
      rw [ih]
  have ok (s : Trail ℕ) (a : active ξ d s) :
      Agree M N (level ξ d s) (paired s (translate k s)) := by
    induction s with
    | nil => exact h
    | cons q s ih =>
      obtain ⟨i,p⟩ := q
      exact hk s _ i (ih a.1) a.2 p
  refine ⟨e,trail_nil g,trail_edge g,fun s j => ?_⟩
  have pos := positions (trail_nil g) (trail_edge g) ξ d s
  unfold colors
  rw [← pos.2.1]
  refine and_congr_right fun a => ?_
  have hg := ok s a
  rw [← tr] at hg
  exact (labels_match pos.1).mp hg.atomic j

theorem readback (hd : ∀ η ≤ ξ, ∃ i, d i = η)
    (h : TreeIso (colors ξ d M) (colors ξ d N)) : Agree M N ξ [] := by
  obtain ⟨e,r,ed,lab⟩ := h
  have aux (β : Ordinal.{0}) (le : β ≤ ξ) (s : Trail ℕ)
      (a : active ξ d s) (eq : level ξ d s = β) : Agree M N β (paired s (e s)) := by
    induction β using WellFoundedLT.induction generalizing s with
    | ind β ih =>
      have pos := positions r ed ξ d s
      refine (agree_iff ..).mpr ⟨(labels_match pos.1).mpr ?_,fun η => ?_⟩
      · intro j
        exact ⟨fun l => ((lab s j).mp ⟨a,l⟩).2,
          fun l => ((lab s j).mpr ⟨pos.2.1.mp a,l⟩).2⟩
      · have small : η.val < β := η.property
        have sub := small.le.trans le
        obtain ⟨i,hi⟩ := hd _ sub
        have child (p : ℕ × ℕ) :
            Agree M N η.val (paired ((i,p)::s) (e ((i,p)::s))) :=
          ih _ small sub _ ⟨a,by rw [hi,eq]; exact small⟩ hi
        constructor
        · intro x
          obtain ⟨q,hq⟩ := (ed i s ((i,x,0)::s)).mp ⟨_,rfl⟩
          have c := child (x,0)
          rw [hq] at c
          exact ⟨q.1,c⟩
        · intro y
          obtain ⟨t,ht⟩ := e.surjective ((i,y,0)::e s)
          obtain ⟨p,rfl⟩ := (ed i s t).mpr ⟨_,ht⟩
          have c := child p
          rw [ht] at c
          exact ⟨p.1,c⟩
  exact aux ξ le_rfl [] trivial rfl

end SingleRows
