import Compare922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

namespace Numerical

open JPCube.Effective (Ar Fn RealVar)
open Computable

def start (i : ℕ) : Node := (i,[])

def follow (a : Node) (i : ℕ) : Node := (a.1,a.2 ++ [i])

def down (t : Node → Prop) (b a : Node) := t a ∧ follow a (b.2.getD a.2.length 0) = b

theorem down_comp {t : Node → Prop} (ht : ComputablePred t) :
    ComputablePred (fun p : Node × Node => down t p.1 p.2) := by
  have q : Primrec (fun p : Node × Node => p.1.2.getD p.2.2.length 0) :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst)
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
  have m := (Primrec.fst.comp (Primrec.snd (α := Node) (β := Node))).pair
    (TypicalConstantSelection.pr_snoc (Primrec.snd.comp Primrec.snd) q)
  exact conj (pre ht Primrec.snd) (Primrec.eq.comp m Primrec.fst).computablePred

theorem down_iff (t : Node → Prop) (i : ℕ) :
    Acc (down t) (start i) ↔ ¬∃ z : X, ∀ n, t (i,pref z n) := by
  constructor
  · rintro h ⟨z,hz⟩
    have f (n : ℕ) : down t (i,pref z (n+1)) (i,pref z n) := by
      refine ⟨hz n,?_⟩
      simp [follow,pref,List.range_succ]
    suffices ∀ a, Acc (down t) a → ∀ n, a ≠ (i,pref z n) from this _ h 0 rfl
    intro a ha
    induction ha with
    | intro a _ ih => rintro n rfl; exact ih _ (f n) (n+1) rfl
  intro h
  by_contra k
  let Bad := {a : Node // ¬Acc (down t) a}
  have step (a : Bad) : ∃ b : Bad, down t b.val a.val := by
    by_contra g
    apply a.property
    exact Acc.intro _ fun b e => of_not_not fun z => g ⟨⟨b,z⟩,e⟩
  choose f g using step
  let a : ℕ → Bad := Nat.rec ⟨start i,k⟩ (fun _ p => f p)
  let z : X := fun n => (f (a n)).val.2.getD (a n).val.2.length 0
  have e (n) : (a n).val = (i,pref z n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have d : follow (a n).val (z n) = (a (n+1)).val := (g (a n)).2
      rw [← d,ih]
      simp [follow,pref,List.range_succ]
  exact h ⟨z,fun n => by rw [← e]; exact (g (a n)).1⟩

structure Ranking (P : ℕ → Prop) where
  before : ℕ → ℕ → Prop
  after : ℕ → ℕ → Prop
  low : Low (fun p : ℕ × ℕ => before p.1 p.2)
  reverse : Low (fun p : ℕ × ℕ => after p.1 p.2)
  dual : ∀ {a b}, P b → (after a b ↔ ¬before a b)
  prior : ∀ {a b}, P b → before a b → P a
  trans : ∀ {a b c}, before a b → before b c → before a c
  strict : ∀ {a}, P a → ¬before a a
  total : ∀ {a b}, P a → P b → before a b ∨ a = b ∨ before b a
  acc : ∀ {a}, P a → Acc before a

theorem ranking {P : ℕ → Prop} (h : High P) : Nonempty (Ranking P) := by
  obtain ⟨t,ht,g⟩ := high_index.mp h
  let R := down t
  have ac (i : ℕ) : P i ↔ Acc R (start i) :=
    (not_not (a := P i)).symm.trans ((not_congr (g i)).trans (down_iff t i).symm)
  let le (a b : ℕ) := cmp R (start a) (start b)
  let lt (a b : ℕ) := shorter R (start a) (start b)
  let r (a b : ℕ) := lt a b ∨ (le a b ∧ a < b)
  let s (a b : ℕ) := lt b a ∨ (le b a ∧ b ≤ a)
  have b : Computable (fun p : ℕ × ℕ => (start p.1,start p.2)) :=
    (fst.pair (const [])).pair (snd.pair (const []))
  have q := down_comp ht
  have l : Low (fun p : ℕ × ℕ => le p.1 p.2) := (cmp.low q).sub b
  have k : Low (fun p : ℕ × ℕ => lt p.1 p.2) := (shorter.low q).sub b
  have w : Computable (fun p : ℕ × ℕ => (p.2,p.1)) := snd.pair fst
  have weak {i j} : r i j → cmp R (start i) (start j) :=
    fun e => e.elim shorter.le And.left
  have dual {a b} (hb : P b) : s a b ↔ ¬r a b := by
    have n := (ac b).mp hb
    constructor
    · rintro (u|⟨u,j⟩) e
      · exact irref n (shorter.weak u (weak e))
      rcases e with d | ⟨_,m⟩
      · exact irref n (cmp.short u d)
      exact (not_lt.mpr j) m
    intro e
    have d : cmp R (start b) (start a) := by
      by_contra f
      by_cases c : Acc R (start a)
      · exact e (.inl (alternative c f))
      have z := alternative n (a := start a) (fun k => c (k.acc n))
      exact f z.le
    rcases le_or_gt b a with m | m
    · exact .inr ⟨d,m⟩
    exact .inl (alternative n (fun k => e (.inr ⟨k,m⟩)))
  refine ⟨⟨r,s,k.or (l.and (Low.atom (Primrec.nat_lt.comp Primrec.fst Primrec.snd).computablePred)),
    (k.sub w).or ((l.sub w).and (Low.atom
      (Primrec.nat_le.comp Primrec.snd Primrec.fst).computablePred)),dual,?_,?_,?_,?_,?_⟩⟩
  · exact fun hb e => (ac _).mpr ((weak e).acc ((ac _).mp hb))
  · intro a b c e f
    rcases e with d | ⟨i,j⟩
    · exact .inl (shorter.weak d (weak f))
    rcases f with d | ⟨m,n⟩
    · exact .inl (cmp.short i d)
    exact .inr ⟨cmp.trans i m,j.trans n⟩
  · exact fun ha => (dual ha).mp (.inr ⟨cmp.refl _ _,le_rfl⟩)
  · intro a b _ hb
    by_cases e : r a b
    · exact .inl e
    rcases (dual hb).mpr e with d | ⟨m,n⟩
    · exact .inr (.inr (.inl d))
    exact .inr (n.eq_or_lt.elim (fun e => .inl e.symm) (fun e => .inr (.inr ⟨m,e⟩)))
  intro a ha
  suffices ∀ x, Acc R x → ∀ j, cmp R (start j) x → Acc r j from
    this _ ((ac _).mp ha) a (cmp.refl _ _)
  intro x hx
  induction hx with
  | intro x _ ih =>
    intro j
    induction j using Nat.strong_induction_on with
    | h j hj =>
      intro f
      apply Acc.intro
      rintro i (t|⟨u,v⟩)
      · obtain ⟨y,g,d⟩ := shorter.weak t f
        exact ih y g i d
      exact hj i v (cmp.trans u f)

end Numerical
end IU922
