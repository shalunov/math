import IU4102JointLiftTests
import IU4102JointSlides
import IU4102LockAction
import IU4102PhysicalPullback
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w u v P G : V}

/-- Carry a free coordinate x through a closed coupling of a and b.
An open image of the tests on (b,x) gives one test code on (x,a). -/
theorem StreamProduct.passThrough (H : ZF V) (hw : omega w) (ad : AD w)
    (prod : StreamProduct w u v) (closed : ClosedCodes w P)
    (cover : ∀ a, maps a w w → ∃ s, s ∈ P ∧ val u s a)
    (left : Spread w u P) (right : Spread w v P) (tests : RealTests w G) :
    ∃ T, RealTests w T ∧ ∀ t x a, val u t x → val v t a → Passes w T t →
      ∃ s b r, s ∈ P ∧ val u s a ∧ val v s b ∧ val u r b ∧ val v r x ∧ Passes w G r := by
  obtain ⟨z,gz,_⟩ := passRealTests H hw ad tests
  obtain ⟨s,sp,_⟩ := cover z gz
  have live : ∃ s, s ∈ P := ⟨s,sp⟩
  obtain ⟨g,glob,run,fix⟩ := greedyMap H hw P
  obtain ⟨f,first,rf⟩ := left.project H hw closed live prod.openProjection glob run
  obtain ⟨h,last,rh⟩ := right.project H hw closed live prod.swap.openProjection glob run
  obtain ⟨i,oi,id'⟩ := stripId H w
  obtain ⟨p,cp⟩ := prod.couple H hw oi first
  obtain ⟨q,oq,rq⟩ := prod.swap.openCoupling H hw prod last oi
  have full : onto p (RealStream w) := by
    intro t gt
    obtain ⟨x,tx⟩ := total prod.fst gt
    obtain ⟨a,ta⟩ := total prod.snd gt
    obtain ⟨s,sp,sa⟩ := cover a (typed prod.snd ta).2
    have gx := (typed prod.fst tx).2
    have gs := closed.1 s sp
    obtain ⟨l,lx,ls⟩ := prod.pair x s gx gs
    obtain ⟨t',lt⟩ := total cp.op.fn (typed prod.fst lx).1
    obtain ⟨tx',ta'⟩ := cp.run _ _ _ _ _ _ lt lx ls (id' x gx)
      ((rf _ _).mpr ⟨s,fix s gs sp,sa⟩)
    exact ⟨l,(prod.uniquePair H hw tx' ta' tx ta) ▸ lt⟩
  obtain ⟨D,gd,pass⟩ := doubleTests H hw tests oq oq
  obtain ⟨T,gt,get⟩ := cp.op.imageTests H hw ad full gd
  refine ⟨T,gt,?_⟩
  intro t x a tx ta ok
  obtain ⟨l,lt,pl⟩ := get _ (typed prod.fst tx).1 ok
  obtain ⟨x',lx⟩ := total prod.fst (typed cp.op.fn lt).1
  obtain ⟨y,ly⟩ := total prod.snd (typed cp.op.fn lt).1
  obtain ⟨s,ys⟩ := total glob (typed prod.snd ly).2
  have gs := (typed glob ys).2
  obtain ⟨a',sa⟩ := total prod.fst gs
  obtain ⟨b,sb⟩ := total prod.snd gs
  obtain ⟨tx',ta'⟩ := cp.run _ _ _ _ _ _ lt lx ly (id' _ (typed prod.fst lx).2)
    ((rf _ _).mpr ⟨s,ys,sa⟩)
  cases unique prod.fst tx tx'
  cases unique prod.snd ta ta'
  obtain ⟨r,rb,rx⟩ := prod.pair b x (typed prod.snd sb).2 (typed prod.fst tx).2
  have lr := rq _ _ _ _ _ _ ly lx ((rh _ _).mpr ⟨s,ys,sb⟩)
    (id' _ (typed prod.fst tx).2) rb rx
  exact ⟨s,b,r,closed.2 s gs (((run _ _).mp ys).2.approx H hw closed.1 live),
    sa,sb,rb,rx,(pass _ _ _ lr lr pl).1⟩

/-- Regard a tape (x,(y,z)) as a product with base (x,y) and fibre z.
The original tape and all three component tapes are unchanged. -/
theorem StreamProduct.reassociate (H : ZF V) (hw : omega w) (prod : StreamProduct w u v) :
    ∃ p q, StreamProduct w p q ∧
      ∀ t s x y z a, val u t x → val v t a → val u a y → val v a z →
        val u s x → val v s y → val p t s ∧ val q t z := by
  obtain ⟨f,gf,rf⟩ := chain H prod.snd prod.fst
  obtain ⟨q,gq,rq⟩ := chain H prod.snd prod.snd
  obtain ⟨p,gp,rp⟩ := prod.combine H hw prod.fst gf
  have read (t s x y z a : V) (tx : val u t x) (ta : val v t a) (ay : val u a y)
      (az : val v a z) (sx : val u s x) (sy : val v s y) : val p t s ∧ val q t z :=
    ⟨(rp _ _).mpr ⟨(typed prod.fst tx).1,x,y,tx,(rf _ _).mpr ⟨a,ta,ay⟩,sx,sy⟩,
      (rq _ _).mpr ⟨a,ta,az⟩⟩
  have unpack {t s z : V} (ts : val p t s) (tz : val q t z) :
      ∃ x y a, val u t x ∧ val v t a ∧ val u a y ∧ val v a z ∧ val u s x ∧ val v s y := by
    obtain ⟨_,x,y,tx,ty,sx,sy⟩ := (rp _ _).mp ts
    obtain ⟨a,ta,ay⟩ := (rf _ _).mp ty
    obtain ⟨a',ta',az⟩ := (rq _ _).mp tz
    exact ⟨x,y,a,tx,ta,ay,unique prod.snd ta' ta ▸ az,sx,sy⟩
  refine ⟨p,q,⟨gp,gq,?_,?_⟩,read⟩
  · intro s z gs gz
    obtain ⟨x,sx⟩ := total prod.fst gs
    obtain ⟨y,sy⟩ := total prod.snd gs
    obtain ⟨a,ay,az⟩ := prod.pair y z (typed prod.snd sy).2 gz
    obtain ⟨t,tx,ta⟩ := prod.pair x a (typed prod.fst sx).2 (typed prod.fst ay).1
    exact ⟨t,read _ _ _ _ _ _ tx ta ay az sx sy⟩
  intro t t' s z s' z' d ts tz ts' tz' dw
  obtain ⟨x,y,a,tx,ta,ay,az,sx,sy⟩ := unpack ts tz
  obtain ⟨x',y',a',tx',ta',ay',az',sx',sy'⟩ := unpack ts' tz'
  rw [prod.prefixEq _ _ _ _ _ _ _ tx ta tx' ta' dw,
    prod.prefixEq _ _ _ _ _ _ _ ay az ay' az' dw,
    prod.prefixEq _ _ _ _ _ _ _ sx sy sx' sy' dw,and_assoc]

/-- Section in the final prefix tape. Here y can itself code (L,B).
Every passing base has a single residual test for the prefix tape. -/
theorem StreamProduct.passThroughSections (H : ZF V) (hw : omega w) (ad : AD w)
    (prod : StreamProduct w u v) (closed : ClosedCodes w P)
    (cover : ∀ a, maps a w w → ∃ s, s ∈ P ∧ val u s a)
    (left : Spread w u P) (right : Spread w v P) (tests : RealTests w G) :
    ∃ J, RealTests w J ∧ ∀ t x y, val u t x → val v t y → Passes w J t →
      ∃ D, RealTests w D ∧ ∀ a z, val u a y → val v a z → Passes w D z →
        ∃ s b r, s ∈ P ∧ val u s a ∧ val v s b ∧ val u r b ∧ val v r x ∧ Passes w G r := by
  obtain ⟨T,gt,get⟩ := prod.passThrough H hw ad closed cover left right tests
  obtain ⟨p,q,assoc,read⟩ := prod.reassociate H hw
  obtain ⟨J,gj,sec'⟩ := assoc.sections H hw ad gt
  refine ⟨J,gj,?_⟩
  intro t x y tx ty ok
  obtain ⟨D,gd,pass⟩ := sec' _ (typed prod.fst tx).1 ok
  refine ⟨D,gd,?_⟩
  intro a z ay az pz
  obtain ⟨l,lx,la⟩ := prod.pair x a (typed prod.fst tx).2 (typed prod.fst ay).1
  obtain ⟨lt,lz⟩ := read _ _ _ _ _ _ lx la ay az tx ty
  exact get l x a lx la ((pass _ _ lt lz).mp pz)

/-- Spell out y = (L,B), constructing a = (y,z) for each passing z. -/
theorem StreamProduct.passThroughPrefix (H : ZF V) (hw : omega w) (ad : AD w)
    (prod : StreamProduct w u v) (closed : ClosedCodes w P)
    (cover : ∀ a, maps a w w → ∃ s, s ∈ P ∧ val u s a)
    (left : Spread w u P) (right : Spread w v P) (tests : RealTests w G) :
    ∃ J, RealTests w J ∧ ∀ t x y L B, val u t x → val v t y → val u y L → val v y B →
      Passes w J t → ∃ D, RealTests w D ∧ ∀ z, maps z w w → Passes w D z →
        ∃ a s b r, val u a y ∧ val v a z ∧ s ∈ P ∧ val u s a ∧ val v s b ∧
          val u r b ∧ val v r x ∧ Passes w G r := by
  obtain ⟨J,gj,sec'⟩ := prod.passThroughSections H hw ad closed cover left right tests
  refine ⟨J,gj,?_⟩
  intro t x y L B tx ty _ _ ok
  obtain ⟨D,gd,get⟩ := sec' _ _ _ tx ty ok
  refine ⟨D,gd,?_⟩
  intro z gz pz
  obtain ⟨a,ay,az⟩ := prod.pair y z (typed prod.snd ty).2 gz
  obtain ⟨s,b,r,hit⟩ := get a z ay az pz
  exact ⟨a,s,b,r,ay,az,hit⟩

#print axioms StreamProduct.passThrough
#print axioms StreamProduct.reassociate
#print axioms StreamProduct.passThroughSections
#print axioms StreamProduct.passThroughPrefix
end IU4102.Native
