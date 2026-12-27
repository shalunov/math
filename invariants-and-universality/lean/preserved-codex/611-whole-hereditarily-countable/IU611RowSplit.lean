import IU611Fibres

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

def RowLink (M : Sets.{u}) (r p q : M.obj) :=
  ∃ f g, M.mem f p ∧ M.mem g q ∧ Cross M r f g

def SplitSet (M : Sets.{u}) (r v h : M.obj) :=
  ∀ w, M.mem w h ↔ ∃ p q, M.mem p v ∧ M.mem q v ∧ RowLink M r p q ∧ Product M p q w

def Projects (M : Sets.{u}) (w i j k : M.obj) :=
  ∀ f g x y, M.atPair w f g → M.atPair f i x → M.atPair g j y → M.atPair k x y

theorem splitsExist (r v : M.obj) : ∃ h, SplitSet M r v h := by
  let P := fun w => ∃ p q, M.mem p v ∧ M.mem q v ∧ RowLink M r p q ∧ Product M p q w
  obtain ⟨h,l⟩ := separate (M.power (M.sUnion v |> fun b => rect M b b)) (P:=P)
    (by unfold P RowLink Cross Product;repeat' foStep)
  refine ⟨_,fun _ => (l _).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨_,_,p,q,_,w⟩
  apply (z.power_spec ..).mpr
  intro t ht
  obtain ⟨_,_,x,y,rfl⟩ := (w _).mp ht
  exact rectMem ((z.union_spec ..).mpr ⟨_,p,x⟩) ((z.union_spec ..).mpr ⟨_,q,y⟩)

structure World (M : Sets.{u}) [ZF M] (c r a u s g b t : M.obj) : Prop where
  cantor : Cantor M c
  eqv : EquivalenceOn M c r
  inside : M.sub a c
  single : Conditions M u a s
  grid : Grid M r s g
  prod : Product M a a b
  pair : Conditions M u b t

theorem World.cross (k : World M c r a u s g b t) (m : Row M r a n p)
    (l : Row M r a n q) (x' : M.atPair p i x) (y' : M.atPair q j y) (e : M.atPair r x y) :
    Cross M r p q := by
  intro h i v w pv qw
  have vx := m.2 _ _ _ _ pv x'
  have yw := l.2 _ _ _ _ y' qw
  have hc := k.inside _ (m.real pv)
  have xc := k.inside _ (m.real x')
  have yc := k.inside _ (l.real y')
  have wc := k.inside _ (l.real qw)
  exact k.eqv.2.2.2 _ _ _ hc yc wc (k.eqv.2.2.2 _ _ _ hc xc yc vx e) yw

theorem World.refineSplit (k : World M c r a u s g b t) (hn : M.mem n M.omega)
    (st : Stages M r a u n v) (split : SplitSet M r v h) (dense : Dense M g d)
    (hi : M.sub i n) (hj : M.sub j n) (hw : M.mem w h) :
    ∃ w', M.mem w' h ∧ M.sub w' w ∧ ∃ y, M.mem y d ∧ Projects M w' i j y := by
  obtain ⟨p,q,hp,hq,⟨_,_,mf,mg,l⟩,prod⟩ := (split _).mp hw
  have ps := (st _).mp hp
  have qs := (st _).mp hq
  obtain ⟨x,hx,fx⟩ := fibreExists ps hn hi k.single
  obtain ⟨y,hy,fy⟩ := fibreExists qs hn hj k.single
  have e := ((ps.2.2 _ mf).entry hi).2
  have z' := ((qs.2.2 _ mg).entry hj).2
  have link : Link M r x y :=
    ⟨_,_,(fx _).mpr ⟨_,mf,e⟩,(fy _).mpr ⟨_,mg,z'⟩,l _ _ _ _ e z'⟩
  obtain ⟨_,z0⟩ := productExists x y
  obtain ⟨d',hd,sub⟩ := dense.2 _ ((k.grid _).mpr ⟨_,_,hx,hy,link,z0⟩)
  obtain ⟨x',y',x's,y's,⟨_,_,u,v,eq⟩,z1⟩ := (k.grid _).mp (dense.1 _ hd)
  obtain ⟨xx,yy⟩ := unproduct z0 z1 sub u v
  obtain ⟨_,pp,xp⟩ := (fx _).mp (xx _ u)
  obtain ⟨_,qq,yq⟩ := (fy _).mp (yy _ v)
  obtain ⟨p',p1,s1,a1,b1⟩ := restrictFibre ps hn hi ((k.single _).mp x's).2.2 pp xp u
  obtain ⟨q',q1,s2,a2,b2⟩ := restrictFibre qs hn hj ((k.single _).mp y's).2.2 qq yq v
  have cr := k.cross (ps.2.2 _ pp) (qs.2.2 _ qq) xp yq eq
  obtain ⟨_,pr⟩ := productExists p' q'
  refine ⟨_,(split _).mpr ⟨_,_,(st _).mpr p1,(st _).mpr q1,⟨_,_,a1,a2,cr⟩,pr⟩,
    productSub pr prod s1 s2,_,hd,?_⟩
  intro f g x y m f' g'
  obtain ⟨u,v⟩ := (productPair pr).mp m
  exact (productPair z1).mpr ⟨b1 _ _ u f',b2 _ _ v g'⟩

end IU611.Fusion
