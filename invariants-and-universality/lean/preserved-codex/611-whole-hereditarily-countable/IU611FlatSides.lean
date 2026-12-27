import IU611Flat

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

variable (k0 : Flat M c u a s v g) {o : Bool}
include k0

theorem Flat.face (mi : M.mem i g) (o : Bool) :
    ∃ d e, M.mem d s ∧ M.mem e s ∧ Side M o i d ∧
      ∀ x y, Flip M o i x y ↔ M.mem x d ∧ M.mem y e := by
  obtain ⟨d,e,md,me,⟨x,y,hx,hy,_⟩,p⟩ := (k0.grid _).mp mi
  cases o
  · exact ⟨_,_,md,me,fun _ => ⟨fun h => ⟨_,(productPair p).mpr ⟨h,hy⟩⟩,
      fun ⟨_,h⟩ => ((productPair p).mp h).1⟩,fun _ _ => productPair p⟩
  exact ⟨_,_,me,md,fun _ => ⟨fun h => ⟨_,(productPair p).mpr ⟨hx,h⟩⟩,
    fun ⟨_,h⟩ => ((productPair p).mp h).2⟩,fun _ _ => (productPair p).trans and_comm⟩

theorem Flat.oriented (md : M.mem d s) (me : M.mem e s) (o : Bool) :
    ∃ i, M.mem i g ∧ ∀ x y, Flip M o i x y ↔ M.mem x d ∧ M.mem y e := by
  cases o
  · obtain ⟨_,p⟩ := productExists d e
    exact ⟨_,k0.gridAt md me p,fun _ _ => productPair p⟩
  obtain ⟨_,p⟩ := productExists e d
  exact ⟨_,k0.gridAt me md p,fun _ _ => (productPair p).trans and_comm⟩

theorem Flat.lift (tri : Trio M v g s h) (o : Bool) (hw : M.mem w h) (dense : Dense M g m) :
    ∃ w' v, M.mem w' h ∧ M.sub w' w ∧ M.mem v m ∧ SideLe M o w' v := by
  obtain ⟨i,j,hi,hj,_,prod⟩ := (tri _).mp hw
  obtain ⟨d,e,hd,he,_,face⟩ := k0.face hi o
  obtain ⟨_,vp⟩ := productExists d j
  obtain ⟨_,m',sub⟩ := dense.2 _ (k0.gridAt hd hj vp)
  obtain ⟨d',j',hd',hj',⟨_,_,mx,my,_⟩,vp'⟩ := (k0.grid _).mp (dense.1 _ m')
  obtain ⟨d'd,j'j⟩ := unproduct vp vp' sub mx my
  obtain ⟨i',hi',fi⟩ := k0.oriented hd' he o
  have le (x y) (h : Flip M o i' x y) : Flip M o i x y :=
    (face _ _).mpr (And.imp (d'd _) id ((fi _ _).mp h))
  have sub' : M.sub i' i := by
    obtain ⟨_,_,_,_,_,p⟩ := (k0.grid _).mp hi'
    intro x hx
    obtain ⟨l,r,_,_,rfl⟩ := (p _).mp hx
    cases o
    · exact le l r hx
    exact le r l hx
  obtain ⟨_,pr⟩ := productExists i' j'
  refine ⟨_,_,k0.triAt tri hi' hj' pr,productSub pr prod sub' j'j,m',?_⟩
  intro x y z h
  obtain ⟨xx,zz⟩ := (productPair pr).mp h
  exact (productPair vp').mpr ⟨((fi _ _).mp (orientIff.mp xx)).1,zz⟩

theorem Flat.proj (tri : Trio M v g s h) (o : Bool) :
    Projection M h g (SideLe M o) := by
  refine ⟨sideDef o,?_,?_,?_,fun _ _ => k0.lift tri o⟩
  · exact fun _ _ _ _ _ _ s r _ _ _ m => s _ (r _ _ _ m)
  · exact fun _ _ _ _ _ _ s r _ _ _ m => r _ _ _ (s _ m)
  intro w hw
  obtain ⟨_,j,hi,hj,_,p⟩ := (tri _).mp hw
  obtain ⟨d,_,hd,_,side,_⟩ := k0.face hi o
  obtain ⟨_,vp⟩ := productExists d j
  obtain ⟨l,q⟩ := projectSide p side vp
  exact ⟨_,k0.gridAt hd hj vp,l,fun _ _ => q _⟩

end IU611.Fusion
