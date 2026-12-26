import IU4102SuccessorValues
import IU4103Caps
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- The rank-zero label is the actual real, even in a limit ladder which
reads rank zero. The final threshold row Q₀ is a separate singleton. -/
def RankRead (C E i x U : V) : Prop :=
  row C i x ∧ ((void i ∧ U = x) ∨
    (¬ void i ∧ ∀ y, y ∈ U ↔ row C i y ∧ rel E i x y))

def zeroF (i : Nat) : F := .all (.imp (.mem 0 (i+1)) .bot)

theorem zeroS (s : Nat → V) (i : Nat) : sat (zeroF i) s ↔ void (s i) := by
  simp only [zeroF,void,sat,push,Not]

def rankReadF (C E i x U : Nat) : F :=
  both (rowF C i x) (alt (both (zeroF i) (.eq U x))
    (both (.imp (zeroF i) .bot)
      (.all (iffF (.mem 0 (U+1)) (both (rowF (C+1) (i+1) 0)
        (relF (E+1) (i+1) (x+1) 0))))))

theorem rankReadS (s : Nat → V) (C E i x U : Nat) :
    sat (rankReadF C E i x U) s ↔ RankRead (s C) (s E) (s i) (s x) (s U) := by
  simp only [rankReadF,RankRead,andS,orS,zeroS,iffS,sat,push,rowS,relS,Not]

def RankReader (C E i q : V) : Prop :=
  ∀ p, p ∈ q ↔ ∃ x U, pair p x U ∧ RankRead C E i x U

def rankReaderF (C E i q : Nat) : F :=
  .all (iffF (.mem 0 (q+1))
    (ex (ex (both (pairF 2 1 0) (rankReadF (C+3) (E+3) (i+3) 1 0)))))

theorem rankReaderS (s : Nat → V) (C E i q : Nat) :
    sat (rankReaderF C E i q) s ↔ RankReader (s C) (s E) (s i) (s q) := by
  simp only [rankReaderF,RankReader,sat,iffS,exS,andS,pairS,rankReadS,push]

theorem rankReadExists (H : ZF V) {C E i x : V}
    (dom : internal (row C i)) (hx : row C i x) :
    ∃ U, ∀ T, RankRead C E i x T ↔ T = U := by
  by_cases h : void i
  · exact ⟨x,fun T => ⟨fun k => k.2.elim And.right (fun e => (e.1 h).elim),
      fun e => ⟨hx,.inl ⟨h,e⟩⟩⟩⟩
  · obtain ⟨D,d⟩ := dom
    obtain ⟨U,e⟩ := classReadExists H D E i x
    have link (T : V) : ClassRead D E i x T ↔
        ∀ y, y ∈ T ↔ row C i y ∧ rel E i x y :=
      ⟨fun k y => (k y).trans (and_congr_left fun _ => d y),
       fun k y => (k y).trans (and_congr_left fun _ => (d y).symm)⟩
    refine ⟨U,fun T => ⟨?_,?_⟩⟩
    · intro k
      exact k.2.elim (fun h' => (h h'.1).elim)
        (fun d' => (e T).mp ((link T).mpr d'.2))
    · intro k
      exact ⟨hx,.inr ⟨h,(link T).mp ((e T).mpr k)⟩⟩

theorem rankReaderExists (H : ZF V) {C E i : V} (dom : internal (row C i)) :
    ∃ q, ∀ q', RankReader C E i q' ↔ q' = q := by
  obtain ⟨q,g,e⟩ := makeGraph (A := row C i) (B := fun _ => True) H dom (RankRead C E i)
    (ex (both (pairF 1 2 0) (rankReadF 3 4 5 2 0)))
    (push C (push E fun _ => i))
    (by intros; simp only [exS,andS,pairS,rankReadS,push])
    (fun _ _ _ _ => trivial) (fun _ hx => rankReadExists H dom hx)
  have eq : RankReader C E i q := by
    intro p
    constructor
    · intro hp
      obtain ⟨x,U,_,_,h⟩ := g.1 p hp
      exact ⟨x,U,h,((e x U).mp ⟨p,hp,h⟩).2⟩
    · rintro ⟨x,U,k,h⟩
      obtain ⟨q',q'q,k'⟩ := (e x U).mpr ⟨h.1,h⟩
      exact (pairEq H k' k) ▸ q'q
  exact ⟨q,fun q' => ⟨fun h => ext H fun p => (h p).trans (eq p).symm,fun h => h.symm ▸ eq⟩⟩

theorem rankReaderValue (H : ZF V) {C E i q x U : V} (h : RankReader C E i q) :
    val q x U ↔ RankRead C E i x U := by
  constructor
  · rintro ⟨p,hp,k⟩
    obtain ⟨y,T,k',r⟩ := (h p).mp hp
    obtain ⟨rfl,rfl⟩ := pairInj k k'
    exact r
  · intro r
    obtain ⟨p,k⟩ := pairExists H x U
    exact ⟨p,(h p).mpr ⟨x,U,k,r⟩,k⟩

/-- Uniform one-set internal bank of every canonical rank-value graph. It is
formed by Replacement of a formula with a unique value, including at zero. -/
theorem rankReaderFamily (H : ZF V) {w a L C E Q : V}
    (t : tower w a L C E Q) :
    ∃ F, fam F (fun i => le i a) ∧
      ∀ i q, val F i q ↔ le i a ∧ RankReader C E i q := by
  obtain ⟨A,hA⟩ := adjunction H a a
  exact makeGraph H ⟨A,hA⟩ (RankReader C E)
    (ex (both (pairF 1 2 0) (rankReaderF 3 4 2 0)))
    (push C (fun _ => E))
    (by intros; simp only [exS,andS,pairS,rankReaderS,push])
    (fun _ _ _ _ => trivial)
    (fun i hi => rankReaderExists H (rowSet t.1 hi))

theorem rankFamilyValue (H : ZF V) {F C E i x U a : V}
    (fF : fam F (fun j => le j a))
    (rF : ∀ j q, val F j q ↔ le j a ∧ RankReader C E j q) (hi : le i a) :
    rel F i x U ↔ RankRead C E i x U := by
  constructor
  · rintro ⟨q,hq,h⟩
    exact (rankReaderValue H ((rF i q).mp hq).2).mp h
  · intro h
    obtain ⟨q,hq⟩ := total fF hi
    exact ⟨q,hq,(rankReaderValue H ((rF i q).mp hq).2).mpr h⟩

end IU4102.Native
