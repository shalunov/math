import IU4102HeightOne
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem successorDiagramRow (H : ZF V) {w a L C E Q j i : V}
    (t : tower w a L C E Q) (ia : le i a) (s : succ j i) :
    ∀ x, row C i x ↔ graph x (el w) (row C j) := by
  have pos : ¬ void i := fun h => h j ((s j).mpr (.inr rfl))
  intro x
  refine ((t.2.2.2 i ia).1 x).trans ⟨?_,fun g => .inr (.inl ⟨j,s,g⟩)⟩
  rintro (k|⟨j',hj,g⟩|k)
  · exact (pos k.1).elim
  · exact (succUniq H hj s) ▸ g
  · exact (k.1.2 ⟨j,s⟩).elim

/-- At a positive successor, a value is the set of quotient values of
its evaluated predecessor entries, not their raw presentation codes. -/
def SuccessorRange (p x A : V) : Prop :=
  ∀ u, u ∈ A ↔ ∃ k y, val x k y ∧ val p y u

def successorRangeF (p x A : Nat) : F :=
  .all (iffF (.mem 0 (A+1))
    (ex (ex (both (valF (x+3) 1 0) (valF (p+3) 0 2)))))

theorem successorRangeS (s : Nat → V) (p x A : Nat) :
    sat (successorRangeF p x A) s ↔ SuccessorRange (s p) (s x) (s A) := by
  simp only [successorRangeF,SuccessorRange,sat,iffS,exS,andS,valS,push]

theorem successorRangeExists (H : ZF V) {A B D : V → Prop} {x p : V}
    (gx : graph x A B) (gp : graph p B D) :
    ∃ U, ∀ T, SuccessorRange p x T ↔ T = U := by
  obtain ⟨f,_,hf⟩ := chain H gx gp
  obtain ⟨U,hU⟩ := rangeSetExists H f
  exact ⟨U,fun T => ⟨fun h => (hU T).mp (fun u =>
    (h u).trans (exists_congr fun k => (hf k u).symm)),fun e => e.symm ▸
      (show SuccessorRange p x U from fun u =>
        (((hU U).mpr rfl) u).trans (exists_congr fun k => hf k u))⟩⟩

theorem successorValueExact (H : ZF V) {w a L C E Q j i p x y A B : V}
    (t : tower w a L C E Q) (ia : le i a) (s : succ j i)
    (gp : graph p (row C j) (row Q j))
    (kp : ∀ u v, row C j u → row C j v → (kernel p u v ↔ rel E j u v))
    (hx : row C i x) (hy : row C i y)
    (hA : SuccessorRange p x A) (hB : SuccessorRange p y B) :
    rel E i x y ↔ A = B := by
  have pos : ¬ void i := fun h => h j ((s j).mpr (.inr rfl))
  have gx := (successorDiagramRow H t ia s x).mp hx
  have gy := (successorDiagramRow H t ia s y).mp hy
  have hitI {f g U T : V} (rU : SuccessorRange p f U) (rT : SuccessorRange p g T)
      (gf : graph f (el w) (row C j)) (gg : graph g (el w) (row C j)) :
      hit E j f g ↔ sub U T := by
    constructor
    · intro h u hu
      obtain ⟨k,b,hb,bp⟩ := (rU u).mp hu
      obtain ⟨l,c,hc,e⟩ := h k b hb
      obtain ⟨d,bd,cd⟩ := (kp b c (typed gf hb).2 (typed gg hc).2).mpr e
      exact (rT u).mpr ⟨l,c,hc,(unique gp bd bp) ▸ cd⟩
    · intro h k b hb
      obtain ⟨u,bp⟩ := total gp (typed gf hb).2
      obtain ⟨l,c,hc,cp⟩ := (rT u).mp (h u ((rU u).mpr ⟨k,b,hb,bp⟩))
      exact ⟨l,c,hc,(kp b c (typed gf hb).2 (typed gg hc).2).mp ⟨u,bp,cp⟩⟩
  constructor
  · intro h
    rcases ((relSame H t ia).mp h).2.2 with k|⟨j',hj,r,l⟩|k
    · exact (pos k.1).elim
    · have e := succUniq H hj s
      subst j'
      exact ext H fun u => ⟨(hitI hA hB gx gy).mp r u,(hitI hB hA gy gx).mp l u⟩
    · exact (k.1.2 ⟨j,s⟩).elim
  · intro e
    subst B
    exact (relSame H t ia).mpr ⟨hx,hy,.inr (.inl ⟨j,s,
      (hitI hA hB gx gy).mpr (fun _ h => h),(hitI hB hA gy gx).mpr (fun _ h => h)⟩)⟩

def SuccessorValue (C i p U : V) : Prop := ∃ x, row C i x ∧ SuccessorRange p x U

/-- Exact internal value recursion at any successor of a positive rank.
The output carrier is the ranges of actual assigned diagram rows, not an
assertion that arbitrary externally countable subsets belong to the model. -/
theorem positiveSuccessorValues (H : ZF V) {w a L C E Q i j : V}
    (t : tower w a L C E Q) (lad : ladder w a L) (oa : ord a)
    (ia : le i a) (s : succ j i) (pj : ¬ void j) :
    ∃ p q b, graph p (row C j) (row Q j) ∧
      (∀ y z, row C j y → row C j z → (kernel p y z ↔ rel E j y z)) ∧
      graph q (row C i) (SuccessorValue C i p) ∧
      (∀ x U, val q x U ↔ row C i x ∧ SuccessorRange p x U) ∧
      graph b (row Q i) (SuccessorValue C i p) ∧ inj b ∧ onto b (SuccessorValue C i p) := by
  have ji := (s j).mpr (.inr rfl)
  have ja : le j a := .inl (subOfLe oa ia j ji)
  have pi : ¬ void i := fun h => h j ji
  obtain ⟨p,gp,_,kp,_⟩ := quotientMap H t lad oa ja pj
  obtain ⟨r,gr,sr,kr,_⟩ := quotientMap H t lad oa ia pi
  obtain ⟨q,gq,eq⟩ := makeGraph (A := row C i) (B := SuccessorValue C i p)
    H (rowSet t.1 ia) (SuccessorRange p)
    (ex (both (pairF 1 2 0) (successorRangeF 3 2 0))) (fun _ => p)
    (by intros; simp only [exS,andS,pairS,successorRangeS,push])
    (fun x _ hx k => ⟨x,hx,k⟩)
    (fun x hx => successorRangeExists H ((successorDiagramRow H t ia s x).mp hx) gp)
  have ker (x y : V) (hx : row C i x) (hy : row C i y) : kernel r x y ↔ kernel q x y := by
    obtain ⟨A,hA⟩ := total gq hx
    obtain ⟨B,hB⟩ := total gq hy
    exact (kr x y hx hy).trans ((successorValueExact H t ia s gp kp hx hy
      ((eq x A).mp hA).2 ((eq y B).mp hB).2).trans (kerEq gq hA hB).symm)
  obtain ⟨b,gb,eb⟩ := descend H (rowSet t.2.2.1 ia) gr sr gq (by
    rintro x y ⟨u,xu,yu⟩
    exact (ker x y (typed gr xu).1 (typed gr yu).1).mp ⟨u,xu,yu⟩)
  refine ⟨p,q,b,gp,kp,gq,eq,gb,?_,?_⟩
  · intro u v A h k
    obtain ⟨x,xu,xA⟩ := (eb u A).mp h
    obtain ⟨y,yv,yA⟩ := (eb v A).mp k
    exact (kerEq gr xu yv).mp ((ker x y (typed gr xu).1 (typed gr yv).1).mpr ⟨A,xA,yA⟩)
  · rintro A ⟨x,hx,hA⟩
    obtain ⟨u,xu⟩ := total gr hx
    exact ⟨u,(eb u A).mpr ⟨x,xu,(eq x A).mpr ⟨hx,hA⟩⟩⟩

end IU4102.Native
