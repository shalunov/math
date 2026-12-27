import IU611Triangles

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

def Orient (M : Sets.{u}) (o : Bool) (x y : M.obj) :=
  if o then M.ordered y x else M.ordered x y

def SideLe (M : Sets.{u}) (o : Bool) (w v : M.obj) :=
  ∀ x y j, M.atPair w (Orient M o x y) j → M.atPair v x j

def PairLe (M : Sets.{u}) (w v : M.obj) :=
  ∀ x j, M.atPair w x j → M.mem x v

variable {o : Bool} {a' b' d' i' j' w' : M.obj}

omit z in
theorem orientIff : M.mem (Orient M o x y) i ↔ Flip M o i x y := by cases o <;> exact Iff.rfl

theorem sideDef (o : Bool) : DefRel M (SideLe M o) := by
  apply L.D.binary
  apply L.D.congr (P:=fun v => ∀ x y j t, t = Orient M o x y → M.atPair v.1 t j → M.atPair v.2 x j)
  · cases o <;> simp only [Orient,Bool.false_eq_true,ite_false,ite_true] <;> repeat' foStep
  intro v
  exact ⟨fun e x y j => e x y j _ rfl,fun e x y j t h => h.symm ▸ e x y j⟩

theorem projectSide (p : Product M i j w) (s : Side M o i d) (v : Product M d j b') :
    SideLe M o w b' ∧ ∀ v', SideLe M o w v' → M.sub b' v' := by
  constructor
  · intro x y j e
    obtain ⟨u,r⟩ := (productPair p).mp e
    exact (productPair v).mpr ⟨(s _).mpr ⟨_,orientIff.mp u⟩,r⟩
  intro v' h x hx
  obtain ⟨a,_,ha,hb,rfl⟩ := (v _).mp hx
  obtain ⟨_,m⟩ := (s _).mp ha
  exact h _ _ _ ((productPair p).mpr ⟨orientIff.mpr m,hb⟩)

theorem unproduct (v : Product M i j w) (v' : Product M i' j' w') (h : M.sub w' w)
    (hi : M.mem x i') (hj : M.mem y j') : M.sub i' i ∧ M.sub j' j :=
  ⟨fun _ e => ((productPair v).mp (h _ ((productPair v').mpr ⟨e,hj⟩))).1,
    fun _ e => ((productPair v).mp (h _ ((productPair v').mpr ⟨hi,e⟩))).2⟩

theorem Frame3.liftSide (k : Frame3 M c r u a s p b t g) (tri : Trio M r t s h)
    (o : Bool) (hw : M.mem w h) (dense : Dense M g m) :
    ∃ w' v, M.mem w' h ∧ M.sub w' w ∧ M.mem v m ∧ SideLe M o w' v := by
  obtain ⟨i,j,d,hi,hj,prod,_,side,hd,link⟩ := k.face tri hw o
  obtain ⟨v,vp⟩ := productExists d j
  obtain ⟨v',e,sub⟩ := dense.2 v ((k.grid _).mpr ⟨_,_,hd,hj,link,vp⟩)
  obtain ⟨d',j',hd',hj',⟨x,y,mx,my,rxy⟩,vp'⟩ := (k.grid _).mp (dense.1 _ e)
  obtain ⟨d'd,j'j⟩ := unproduct vp vp' sub mx my
  obtain ⟨w,xy⟩ := (side _).mp (d'd _ mx)
  obtain ⟨i',hi',i'i,l,n⟩ := sideSlice k.corr hi ((k.cond _).mp hd').2.2 xy mx
  have q := k.contact hi' hj' o false ⟨_,_,_,l,my,rxy⟩
  obtain ⟨w',v⟩ := productExists i' j'
  refine ⟨_,_,(tri _).mpr ⟨_,_,hi',hj',q,v⟩,productSub v prod i'i j'j,e,?_⟩
  intro x y z h
  obtain ⟨xx,zz⟩ := (productPair v).mp h
  exact (productPair vp').mpr ⟨n _ _ (orientIff.mp xx),zz⟩

theorem Frame3.projectSide (k : Frame3 M c r u a s p b t g) (tri : Trio M r t s h) (o : Bool) :
    Projection M h g (SideLe M o) := by
  refine ⟨sideDef o,?_,?_,?_,fun _ _ => k.liftSide tri o⟩
  · exact fun _ _ _ _ _ _ s r _ _ _ m => s _ (r _ _ _ m)
  · exact fun _ _ _ _ _ _ s r _ _ _ m => r _ _ _ (s _ m)
  intro w hw
  obtain ⟨_,j,d,_,hj,prod,_,side,hd,link⟩ := k.face tri hw o
  obtain ⟨_,vp⟩ := productExists d j
  obtain ⟨l,q⟩ := Fusion.projectSide prod side vp
  exact ⟨_,(k.grid _).mpr ⟨_,_,hd,hj,link,vp⟩,l,fun _ _ => q _⟩

end IU611.Fusion
