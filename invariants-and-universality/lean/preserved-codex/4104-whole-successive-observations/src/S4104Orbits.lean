import S4104Flip
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
namespace IU4104.Successive
open IU4102 IU4103 IU4103.Form IU4101 IU4102.Native
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q θ K P j m z o : V}

variable {x y f g J p A U D : V}

def FullList (w J o x f : V) :=
  ∀ n y, val f n y ↔ n ∈ w ∧ Flip w J o x n y
def fullListF (w J o x f : Nat) : F :=
  .all (.all (iffF (valF (f+2) 1 0)
    (both (.mem 1 (w+2)) (flipF (w+2) (J+2) (o+2) (x+2) 1 0))))
theorem fullListS (s : Nat → V) (w J o x f : Nat) :
    sat (fullListF w J o x f) s ↔ FullList (s w) (s J) (s o) (s x) (s f) := by
  simp only [fullListF,FullList,sat,iffS,andS,valS,flipS,push]

theorem tapeRow (tw : tower w a L C E Q) (za : le z a) (hz : void z) :
    row C z = RealTape w := funext fun _ => propext (zeroCode tw za hz)

theorem listRow (H : ZF V) (tw : tower w a L C E Q) (ha : ord a)
    (oa : le o a) (hz : void z) (s : succ z o) (f : V) :
    row C o f ↔ graph f (el w) (RealTape w) := by
  have za : le z a := .inl (subOfLe ha oa _ (succMem s))
  rw [successorDiagramRow H tw oa s f,tapeRow tw za hz]

/-- One internal graph of rosters, fixed before looking at any
successive observation, any prefix class, or its local bound. -/
theorem rosterBank (H : ZF V) (hw : omega w) (ad : AD w) (ha : ord a)
    (tw : tower w a L C E Q) (oa : le o a) (hz : void z) (s : succ z o) :
    ∃ J F, Masks w J o ∧ graph F (RealTape w) (row C o) ∧
      ∀ x f, val F x f → FullList w J o x f ∧
        ∀ y, (∃ n, val f n y) ↔ RealTape w y ∧ Ezero w x y := by
  obtain ⟨I,h⟩ := finiteMasks H hw ad hz s
  have za : le z a := .inl (subOfLe ha oa _ (succMem s))
  have dom := rowSet tw.1 za
  rw [tapeRow tw za hz] at dom
  obtain ⟨F,v,e⟩ := makeGraph (B:=row C o) H dom
    (fun x f => row C o f ∧ FullList w I o x f)
    (ex (both (pairF 1 2 0) (both (rowF 3 4 0) (fullListF 5 6 4 2 0))))
    (push C (push o (push w fun _ => I)))
    (by intros; simp only [exS,andS,pairS,rowS,fullListS,push])
    (fun _ _ _ u => u.1) (by
      intro x gx
      obtain ⟨f,g,l,_⟩ := flipList H hz s h gx
      refine ⟨f,fun d => ⟨?_,fun u => u.symm ▸
        (show row C o f ∧ FullList w I o x f from ⟨(listRow H tw ha oa hz s f).mpr g,l⟩)⟩⟩
      rintro ⟨dC,t⟩
      exact graphEq H ((listRow H tw ha oa hz s _).mp dC) g
        (fun n y => (t n y).trans (l n y).symm))
  refine ⟨I,F,h,v,fun x f xf => ?_⟩
  obtain ⟨gx,_,r⟩ := (e x f).mp xf
  obtain ⟨d,_,l,t⟩ := flipList H hz s h gx
  exact ⟨r,fun y => (exists_congr fun n => (r n y).trans (l n y).symm).trans (t y)⟩

theorem sameRangeHit (H : ZF V) (tw : tower w a L C E Q)
    (ha : ord a) (oa : le o a) (hz : void z) (s : succ z o)
    (cf : row C o f) (cg : row C o g) (r : RangeSet f A) (t : RangeSet g D) :
    hit E z f g ↔ sub A D := by
  have za : le z a := .inl (subOfLe ha oa _ (succMem s))
  have gf := (successorDiagramRow H tw oa s f).mp cf
  have gg := (successorDiagramRow H tw oa s g).mp cg
  constructor
  · intro u x hx
    obtain ⟨n,nx⟩ := (r x).mp hx
    obtain ⟨l,y,ly,k⟩ := u n x nx
    have xy := ((rankZeroEquality H tw za hz).mp k).2.2
    exact (t x).mpr ⟨l,xy.symm ▸ ly⟩
  · intro u n x nx
    obtain ⟨l,lx⟩ := (t x).mp (u x ((r x).mpr ⟨n,nx⟩))
    exact ⟨l,x,lx,(rankZeroEquality H tw za hz).mpr
      ⟨(typed gf nx).2,(typed gg lx).2,rfl⟩⟩

theorem sameOne (H : ZF V) (tw : tower w a L C E Q)
    (ha : ord a) (oa : le o a) (hz : void z) (s : succ z o)
    (cf : row C o f) (cg : row C o g) (r : RangeSet f A) (t : RangeSet g D) :
    rel E o f g ↔ A = D := by
  have p := sameRangeHit H tw ha oa hz s cf cg r t
  have q := sameRangeHit H tw ha oa hz s cg cf t r
  constructor
  · intro l
    rcases ((relSame H tw oa).mp l).2.2 with z'|⟨k,sk,u,v⟩|e
    · exact (z'.1 z (succMem s)).elim
    · have eq := succUniq H sk s
      subst k
      exact subEq H (p.mp u) (q.mp v)
    exact (e.1.2 ⟨z,s⟩).elim
  rintro rfl
  exact (relSame H tw oa).mpr ⟨cf,cg,.inr (.inl
    ⟨z,s,p.mpr (fun _ l => l),q.mpr (fun _ l => l)⟩)⟩

def RepresentsOrbit (p A U : V) := ∃ f, RangeSet f A ∧ val p f U
def representsOrbitF (p A U : Nat) : F :=
  ex (both (rangeSetF 0 (A+1)) (valF (p+1) 0 (U+1)))
theorem representsOrbitS (s : Nat → V) (p A U : Nat) :
    sat (representsOrbitF p A U) s ↔ RepresentsOrbit (s p) (s A) (s U) := by
  simp only [representsOrbitF,RepresentsOrbit,exS,andS,rangeSetS,valS,push]

/-- The image in the actual Q₁ row is independent of every choice
of binary representative and of every ordering of its finite flips. -/
theorem finiteChangesIntoOne (H : ZF V) (hw : omega w) (ad : AD w)
    (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (oa : le o a) (hz : void z) (s : succ z o) :
    emb (Orbit w) (row Q o) := by
  obtain ⟨_,F,_,gf,v⟩ := rosterBank H hw ad ha tw oa hz s
  obtain ⟨q,g,_,k,_⟩ := quotientMap H tw lad ha oa (fun h => h z (succMem s))
  obtain ⟨B,b,e⟩ := makeGraph (B:=row Q o) H (orbitCarrier H w)
    (RepresentsOrbit q)
    (ex (both (pairF 1 2 0) (representsOrbitF 3 2 0))) (fun _ => q)
    (by intros; simp only [exS,andS,pairS,representsOrbitS,push])
    (fun _ _ _ ⟨_,_,r⟩ => (typed g r).2) (by
      rintro A ⟨x,cx,u⟩
      obtain ⟨f,xf⟩ := total gf cx
      obtain ⟨D,fd⟩ := total g (typed gf xf).2
      have rf : RangeSet f A := fun y => (u y).trans ((v x f xf).2 y).symm
      refine ⟨D,fun T => ⟨?_,fun e => ⟨f,rf,e.symm ▸ fd⟩⟩⟩
      rintro ⟨p,rp,pt⟩
      have l := (sameOne H tw ha oa hz s (typed g pt).1 (typed g fd).1 rp rf).mpr rfl
      exact (kerEq g pt fd).mp ((k _ _ (typed g pt).1 (typed g fd).1).mpr l))
  refine ⟨B,b,fun A D t u r => ?_⟩
  obtain ⟨_,f,rf,ft⟩ := (e _ _).mp u
  obtain ⟨_,p,rp,pt⟩ := (e _ _).mp r
  exact (sameOne H tw ha oa hz s (typed g ft).1 (typed g pt).1 rf rp).mp
    ((k _ _ (typed g ft).1 (typed g pt).1).mp ⟨t,ft,pt⟩)
end IU4104.Successive
