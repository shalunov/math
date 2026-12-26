import IU4102CommonDescent
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def RangeSet (f A : V) : Prop := ∀ y, y ∈ A ↔ ∃ x, val f x y

def rangeSetF (f A : Nat) : F :=
  .all (iffF (.mem 0 (A+1)) (ex (valF (f+2) 0 1)))

theorem rangeSetS (s : Nat → V) (f A : Nat) :
    sat (rangeSetF f A) s ↔ RangeSet (s f) (s A) := by
  simp only [rangeSetF,RangeSet,sat,iffS,exS,valS,push]

theorem rangeSetExists (H : ZF V) (f : V) :
    ∃ A, ∀ B, RangeSet f B ↔ B = A := by
  obtain ⟨u,hu⟩ := H.2.2.2.2.1 f
  obtain ⟨v,hv⟩ := H.2.2.2.2.1 u
  obtain ⟨A,hA⟩ := sep H v (fun y => ∃ x, val f x y) (ex (valF 2 0 1))
    (fun _ => f) (by intro; simp only [exS,valS,push])
  have h : RangeSet f A := by
    intro y
    refine (hA y).trans (and_iff_right_of_imp ?_)
    rintro ⟨x,p,hp,a,b,_,hb,hp'⟩
    exact (hv y).mpr ⟨b,(hu b).mpr ⟨p,hp,(hp' b).mpr (.inr rfl)⟩,(hb y).mpr (.inr rfl)⟩
  exact ⟨A,fun B => ⟨fun k => ext H fun y => (k y).trans (h y).symm,fun e => e.symm ▸ h⟩⟩

/-- Literal first-rank diagram data: no address levels, and all countable
rosters of binary reals are admitted, including repeated assignments. -/
def OneDiagram (w R x : V) : Prop := graph x (el w) (el R)

/-- Rank-zero value set of a first-rank diagram. No representatives are
selected; equality is equality of actual internal sets of binary reals. -/
def OneValue (w R A : V) : Prop := ∃ x, OneDiagram w R x ∧ RangeSet x A

theorem oneDiagramRow (H : ZF V) {w a L C E Q z : V}
    (t : tower w a L C E Q) (one : succ z a) :
    ∀ x, row C a x ↔ graph x (el w) (row C z) := by
  have za := (one z).mpr (.inr rfl)
  have pos : ¬ void a := fun h => h z za
  intro x
  refine ((t.2.2.2 a (.inr rfl)).1 x).trans ⟨?_,fun g => .inr (.inl ⟨z,one,g⟩)⟩
  rintro (k|⟨j,hj,g⟩|k)
  · exact (pos k.1).elim
  · exact (succUniq H hj one) ▸ g
  · exact (k.1.2 ⟨z,one⟩).elim

theorem rankZeroEquality (H : ZF V) {w a L C E Q z x y : V}
    (t : tower w a L C E Q) (za : le z a) (zero : void z) :
    rel E z x y ↔ row C z x ∧ row C z y ∧ x = y := by
  refine (relSame H t za).trans (and_congr_right fun _ => and_congr_right fun _ => ?_)
  refine ⟨?_,fun e => .inl ⟨zero,e⟩⟩
  rintro (e|⟨j,hj,_⟩|e)
  · exact e.2
  · exact (zero j ((hj j).mpr (.inr rfl))).elim
  · exact (e.1.1 zero).elim

theorem oneValueExact (H : ZF V) {w a L C E Q z x y A B : V}
    (t : tower w a L C E Q) (zero : void z) (one : succ z a)
    (hx : row C a x) (hy : row C a y) (hA : RangeSet x A) (hB : RangeSet y B) :
    rel E a x y ↔ A = B := by
  have za : le z a := .inl ((one z).mpr (.inr rfl))
  have p : ¬ void a := fun h => h z ((one z).mpr (.inr rfl))
  have e0 (r s : V) := rankZeroEquality (x := r) (y := s) H t za zero
  have gx := (oneDiagramRow H t one x).mp hx
  have gy := (oneDiagramRow H t one y).mp hy
  have hitI {f g U T : V} (rU : RangeSet f U) (rT : RangeSet g T)
      (gf : graph f (el w) (row C z)) (gg : graph g (el w) (row C z)) :
      hit E z f g ↔ sub U T := by
    constructor
    · intro h u hu
      obtain ⟨k,hk⟩ := (rU u).mp hu
      obtain ⟨l,v,hl,e⟩ := h k u hk
      exact (rT u).mpr ⟨l,((e0 u v).mp e).2.2.symm ▸ hl⟩
    · intro h k u hk
      obtain ⟨l,hl⟩ := (rT u).mp (h u ((rU u).mpr ⟨k,hk⟩))
      exact ⟨l,u,hl,(e0 u u).mpr ⟨(typed gf hk).2,(typed gg hl).2,rfl⟩⟩
  constructor
  · intro h
    rcases ((relSame H t (.inr rfl)).mp h).2.2 with k|⟨j,hj,r,s⟩|k
    · exact (p k.1).elim
    · have jz := succUniq H hj one
      subst j
      exact ext H fun u => ⟨(hitI hA hB gx gy).mp r u,(hitI hB hA gy gx).mp s u⟩
    · exact (k.1.2 ⟨z,one⟩).elim
  · intro e
    subst B
    exact (relSame H t (.inr rfl)).mpr ⟨hx,hy,.inr (.inl ⟨z,one,
      (hitI hA hB gx gy).mpr (fun _ h => h),(hitI hB hA gy gx).mpr (fun _ h => h)⟩)⟩

/-- At height one the book's raw Polish roster space is exactly the model's
displayed graph space. The actual quotient row is bijective to literal
rank-zero value sets of those diagrams. This is not a construction of the
higher-address presentation or a Borel canonization theorem. -/
theorem oneDiagramPresentation (H : ZF V) {w a L C E Q z : V}
    (t : tower w a L C E Q) (lad : ladder w a L) (oa : ord a)
    (zero : void z) (one : succ z a) :
    ∃ R X p q b, (∀ r, r ∈ R ↔ row C z r) ∧ (∀ x, x ∈ X ↔ OneDiagram w R x) ∧
      graph p (el X) (row Q a) ∧ onto p (row Q a) ∧
      graph q (el X) (OneValue w R) ∧ onto q (OneValue w R) ∧
      graph b (row Q a) (OneValue w R) ∧ inj b ∧ onto b (OneValue w R) ∧
      (∀ x A, val q x A ↔ x ∈ X ∧ RangeSet x A) ∧
      (∀ x u A, val p x u → val q x A → val b u A) := by
  obtain ⟨R,hR⟩ := rowSet t.1 (show le z a from .inl ((one z).mpr (.inr rfl)))
  obtain ⟨X,hX⟩ := rowSet t.1 (show le a a from .inr rfl)
  have ht (x : V) : x ∈ X ↔ OneDiagram w R x := by
    have e : row C z = el R := funext fun r => propext (hR r).symm
    exact (hX x).trans ((oneDiagramRow H t one x).trans (e ▸ Iff.rfl))
  have p' : ¬ void a := fun h => h z ((one z).mpr (.inr rfl))
  obtain ⟨p,gp,sp,kp,_⟩ := quotientMap H t lad oa (.inr rfl) p'
  obtain ⟨q,gq,eq⟩ := makeGraph (A := el X) (B := OneValue w R) H ⟨X,fun _ => Iff.rfl⟩
    RangeSet (ex (both (pairF 1 2 0) (rangeSetF 2 0))) (fun _ => X)
    (by intros; simp only [exS,andS,pairS,rangeSetS,push])
    (fun x _ hx h => ⟨x,(ht x).mp hx,h⟩) (fun x _ => rangeSetExists H x)
  have sq : onto q (OneValue w R) := by
    rintro A ⟨x,hx,hA⟩
    exact ⟨x,(eq x A).mpr ⟨(ht x).mpr hx,hA⟩⟩
  have domEq : row C a = el X := funext fun x => propext (hX x).symm
  have gp' : graph p (el X) (row Q a) := domEq ▸ gp
  have ker (x y : V) (hx : x ∈ X) (hy : y ∈ X) : kernel p x y ↔ kernel q x y := by
    obtain ⟨A,hA⟩ := total gq hx
    obtain ⟨B,hB⟩ := total gq hy
    exact (kp x y ((hX x).mp hx) ((hX y).mp hy)).trans
      ((oneValueExact H t zero one ((hX x).mp hx) ((hX y).mp hy)
        ((eq x A).mp hA).2 ((eq y B).mp hB).2).trans (kerEq gq hA hB).symm)
  obtain ⟨b,gb,eb⟩ := descend H (rowSet t.2.2.1 (.inr rfl)) gp' sp gq (by
    rintro x y ⟨u,xu,yu⟩; exact (ker x y (typed gp' xu).1 (typed gp' yu).1).mp ⟨u,xu,yu⟩)
  refine ⟨R,X,p,q,b,hR,ht,gp',sp,gq,sq,gb,?_,?_,eq,?_⟩
  · intro u v A h k
    obtain ⟨x,xu,xA⟩ := (eb u A).mp h
    obtain ⟨y,yv,yA⟩ := (eb v A).mp k
    exact (kerEq gp' xu yv).mp ((ker x y (typed gp' xu).1 (typed gp' yv).1).mpr ⟨A,xA,yA⟩)
  · intro A hA
    obtain ⟨x,xA⟩ := sq A hA
    obtain ⟨u,xu⟩ := total gp' (typed gq xA).1
    exact ⟨u,(eb u A).mpr ⟨x,xu,xA⟩⟩
  · intro x u A xu xA
    exact (eb u A).mpr ⟨x,xu,xA⟩

end IU4102.Native
