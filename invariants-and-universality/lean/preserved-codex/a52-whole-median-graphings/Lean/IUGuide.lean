import IUCorner
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Preferred predecessors are chosen recursively in equal-level slices.
Avoiding all preferred pairs bounds the height of an order-convex set.
-/
noncomputable section
open scoped Classical
open Finset MedianCore.Chains
namespace IUMedian.Thin
variable {I : Type*} [PartialOrder I] {P A : Finset I} {d n : ℕ} {h k : I}

def Line (T : Finset I) := ∀ a ∈ T, ∀ b ∈ T, a ≤ b ∨ b ≤ a

omit [PartialOrder I] in
theorem fibers {J : Type*} [DecidableEq J] (f : I → J) (s : Finset J) {m : ℕ} (h : ∀ i ∈ A, f i ∈ s)
    (hc : ∀ j ∈ s, (A.filter (fun i => f i = j)).card ≤ m) :
    A.card ≤ s.card * m := by
  let b (j : J) := A.filter (fun i => f i = j)
  have sub : A ⊆ s.biUnion b := fun i hi => mem_biUnion.mpr
    ⟨f i,h i hi,mem_filter.mpr ⟨hi,rfl⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  simpa using (sum_le_sum hc)

def Free (f : I → I) (A : Finset I) := ∀ h ∈ A, f h ≠ h → f h ∉ A

def Start (P : Finset I) (h : I) := ∀ j ∈ P, ¬ j < h

def Back (P : Finset I) (f : I → I) (h : I) :=
  (f h = h ∧ Start P h) ∨ Parent P (f h) h

theorem anyBack (P : Finset I) : ∃ f : I → I, ∀ h, Back P f h := by
  have aux (h : I) : ∃ i : I, (i = h ∧ Start P h) ∨ Parent P i h := by
    by_cases t : (P.filter (· < h)).Nonempty
    · obtain ⟨k,hk,m⟩ := exists_maximal t
      exact ⟨k,.inr ⟨(mem_filter.mp hk).1,(mem_filter.mp hk).2,
        fun j hj l e => l.not_ge (m (mem_filter.mpr ⟨hj,e⟩) l.le)⟩⟩
    · exact ⟨h,.inl ⟨rfl,fun j hj l => t ⟨j,mem_filter.mpr ⟨hj,l⟩⟩⟩⟩
  choose f h using aux
  exact ⟨f,h⟩

structure Guide (P : Finset I) (d : ℕ) (f : I → I) : Prop where
  back : ∀ h ∈ P, Back P f h
  short : ∀ A ⊆ P, Within P A → Free f A → ∀ T ⊆ A, Line T → T.card ≤ 3^d

theorem guide (hs : Narrow P d) : ∃ f : I → I, Guide P d f := by
  induction d generalizing P with
  | zero =>
    have no (a : I) (ha : a ∈ P) (b : I) (hb : b ∈ P) (l : a < b) : False := by
      have c := hs b hb {a} (singleton_subset_iff.mpr (mem_filter.mpr ⟨ha,l⟩))
        (by simp [Anti])
      simp at c
    refine ⟨id,?_⟩
    constructor
    · exact fun b hb => .inl ⟨rfl,fun a ha => no a ha b hb⟩
    · intro A sub _ _ T st ln
      rw [pow_zero]
      apply card_le_one.mpr
      intro a ha b hb
      by_contra e
      rcases ln _ ha _ hb with l|l
      · exact no a (sub (st ha)) b (sub (st hb)) (lt_of_le_of_ne l e)
      · exact no b (sub (st hb)) a (sub (st ha)) (lt_of_le_of_ne l (Ne.symm e))
  | succ d ih =>
    let r := lev P (Nat.succ_pos d)
    let Q (n : ℕ) := P.filter (fun h => r h = n)
    have ex (n : ℕ) : ∃ f, Guide (Q n) d f := ih (lev_drop hs n)
    choose g hg using ex
    obtain ⟨a,ha⟩ := anyBack P
    let f (h : I) := if g (r h) h = h then a h else g (r h) h
    have fb (h : I) (hp : h ∈ P) : Back P f h := by
      by_cases eq : g (r h) h = h
      · simpa [Back,f,eq] using ha h
      have hq : h ∈ Q (r h) := mem_filter.mpr ⟨hp,rfl⟩
      have t := ((hg (r h)).back h hq).resolve_left (fun e => eq e.1)
      have e : f h = g (r h) h := ite_eq_right eq
      right
      rw [e]
      obtain ⟨hk,lk,mk⟩ := t
      refine ⟨(mem_filter.mp hk).1,lk,?_⟩
      intro j hj lj jh
      have mon : Monotone r := lev_mono P _
      exact mk j (mem_filter.mpr ⟨hj, le_antisymm (mon jh.le)
        ((mem_filter.mp hk).2.ge.trans (mon lj.le))⟩) lj jh
    refine ⟨f,fb,?_⟩
    intro A sub cv fr T st line
    by_cases non : T.Nonempty
    · obtain ⟨m,hm,mi⟩ := exists_minimal non
      have b (t : I) (ht : t ∈ T) : r m ≤ r t ∧ r t ≤ r m + 2 := by
        have l : m ≤ t := (line _ hm _ ht).elim id (mi ht)
        refine ⟨lev_mono P _ l,?_⟩
        rcases l.eq_or_lt with e|l
        · rw [e]; omega
        have par := (fb t (sub (st ht))).resolve_left (fun e => e.2 m (sub (st hm)) l)
        exact oscillation hs _ sub cv (st ht) (st hm) l par (fr _ (st ht) par.2.1.ne)
      have bound (n : ℕ) : (T.filter (fun t => r t = n)).card ≤ 3^d := by
        let S := A.filter (fun t => r t = n)
        apply (hg n).short S
        · exact filter_subset_filter _ sub
        · intro u hu v hv j hj l u'
          exact mem_filter.mpr ⟨cv _ (mem_filter.mp hu).1 _ (mem_filter.mp hv).1
            _ (mem_filter.mp hj).1 l u',(mem_filter.mp hj).2⟩
        · intro h hh e t
          obtain ⟨hm',eq⟩ := mem_filter.mp hh
          have fe : f h = g n h := by simp [f,eq,e]
          exact fr _ hm' (by rwa [fe]) (fe.symm ▸ (mem_filter.mp t).1)
        · exact filter_subset_filter _ st
        · exact fun _ x _ y => line _ (mem_filter.mp x).1 _ (mem_filter.mp y).1
      have c := fibers (A:=T) (fun t => r t - r m) (range 3)
        (fun t ht => mem_range.mpr (by have := b t ht; omega)) (m:=3^d)
        (fun i _ => by
          apply (card_le_card _).trans (bound (r m + i))
          intro t ht
          obtain ⟨e₁,e₂⟩ := mem_filter.mp ht
          exact mem_filter.mpr ⟨e₁,by have := b t e₁; omega⟩)
      rwa [card_range, mul_comm, ← pow_succ] at c
    · rw [not_nonempty_iff_eq_empty.mp non,card_empty]
      exact Nat.zero_le _

end IUMedian.Thin
