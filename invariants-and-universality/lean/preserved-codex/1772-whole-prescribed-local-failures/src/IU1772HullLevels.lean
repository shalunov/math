import IU1772HullPower
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Hulls
open IUActualGroundForcing ZFSet Thin Spines
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


def Transitive (X : ZFSet.{u}) := ∀ x ∈ X, x ⊆ X

def Tower (N L : ZFSet.{u}) : Nat → ZFSet.{u} → Prop
  | 0, U => U = L
  | k+1, U => ∃ V, Tower N L k V ∧ Pow N V U

def Level (M N L U : ZFSet.{u}) :=
  L ⊆ U ∧ Transitive U ∧ HasIndex M N U ∧ ∃ k, Tower N L k U
def Reaches (M N L x : ZFSet.{u}) :=
  ∀ U, Level M N L U → ∃ V, Level M N L V ∧ U ⊆ V ∧ x ∈ V
def PowerStep (M N : ZFSet.{u}) :=
  ∀ {U V}, HasIndex M N U → Pow N U V → HasIndex M N V

theorem base_level (W : Space N) (sub : M ⊆ N) (V : Indexed M L) (o : OrdinalSet L) :
    Level M N L L :=
  ⟨fun _ k => k,fun _ h _ m => o.1 _ h _ m,⟨sub V.1,L,V,identity_below W (sub V.1) (fun _ k => k)⟩,0,rfl⟩

theorem move (W : Space N) (up : PowerStep M N)
    (l : Level M N L U) (h : Pow N U V) : Level M N L V ∧ U ⊆ V := by
  have sub : U ⊆ V := fun _ k => (h.2 _).mpr ⟨W.down l.2.2.1.1 k,l.2.1 _ k⟩
  obtain ⟨k,c⟩ := l.2.2.2
  exact ⟨⟨fun _ m => sub (l.1 m),fun _ m _ p => sub (((h.2 _).mp m).2 p),
    up l.2.2.1 h,k+1,U,c,h⟩,sub⟩

theorem at_base (h : x ∈ L) : Reaches M N L x :=
  fun U l => ⟨U,l,fun _ k => k,l.1 h⟩

theorem Reaches.down (r : Reaches M N L X) (h : x ∈ X) : Reaches M N L x := by
  intro U u
  obtain ⟨V,v,b,m⟩ := r U u
  exact ⟨V,v,b,v.2.1 _ m h⟩

theorem Reaches.together (rx : Reaches M N L x) (ry : Reaches M N L y)
    (l : Level M N L U) : ∃ V, Level M N L V ∧ U ⊆ V ∧ x ∈ V ∧ y ∈ V := by
  obtain ⟨A,a,r,m⟩ := rx _ l
  obtain ⟨V,v,s,p⟩ := ry _ a
  exact ⟨V,v,fun _ e => s (r e),s m,p⟩

section
variable (W : Space N) (up : PowerStep M N)
include W up

theorem subset_level (xm : x ∈ N) (xu : x ⊆ U) (u : Level M N L U) :
    ∃ V, Level M N L V ∧ U ⊆ V ∧ x ∈ V := by
  obtain ⟨V,h⟩ := W.power u.2.2.1.1
  have l := move W up u h
  exact ⟨V,l.1,l.2,(h.2 _).mpr ⟨xm,xu⟩⟩

theorem Reaches.subset (r : Reaches M N L X) (xm : x ∈ N) (b : x ⊆ X) : Reaches M N L x := by
  intro U u
  obtain ⟨V,v,h,m⟩ := r _ u
  obtain ⟨A,a,s,p⟩ := subset_level W up xm (fun _ k => v.2.1 _ m (b k)) v
  exact ⟨A,a,fun _ k => s (h k),p⟩

theorem Reaches.power (r : Reaches M N L X) (ym : Y ∈ N) (b : ∀ y ∈ Y, y ⊆ X) :
    Reaches M N L Y := by
  intro U u
  obtain ⟨V,v,h,m⟩ := r _ u
  obtain ⟨A,a⟩ := W.power v.2.2.1.1
  obtain ⟨p,s⟩ := move W up v a
  have z : Y ⊆ A := fun y k => (a.2 _).mpr ⟨W.down ym k,fun _ d => v.2.1 _ m (b y k d)⟩
  obtain ⟨D,d,e,q⟩ := subset_level W up ym z p
  exact ⟨D,d,fun _ k => e (s (h k)),q⟩

theorem Reaches.product (r : Reaches M N L X) (p : Reaches M N L Y) : Reaches M N L (prod X Y) := by
  intro U u
  obtain ⟨V,v,h,m,n⟩ := r.together p u
  obtain ⟨A,a⟩ := W.power v.2.2.1.1
  obtain ⟨l,s⟩ := move W up v a
  obtain ⟨B,b⟩ := W.power l.2.2.1.1
  obtain ⟨j,k⟩ := move W up l b
  have xm := W.down v.2.2.1.1 m
  have ym := W.down v.2.2.1.1 n
  have q : prod X Y ⊆ B := by
    intro d t
    obtain ⟨x,xm',y,ym',rfl⟩ := mem_prod.mp t
    have xv := v.2.1 _ m xm'
    have yv := v.2.1 _ n ym'
    have cx := W.down xm xm'
    have cy := W.down ym ym'
    refine (b.2 _).mpr ⟨W.pairing cx cy,?_⟩
    intro z e
    rcases mem_pair.mp e with rfl|rfl
    · exact (a.2 _).mpr ⟨singleton_mem W cx,fun _ p => (mem_singleton.mp p).symm ▸ xv⟩
    exact (a.2 _).mpr ⟨W.double cx cy,fun _ p => (mem_pair.mp p).elim
      (fun e => e.symm ▸ xv) (fun e => e.symm ▸ yv)⟩
  obtain ⟨C,c,d,e⟩ := subset_level W up (W.prod xm ym) q j
  exact ⟨C,c,fun _ w => d (k (s (h w))),e⟩
end

end MixedBV.Ground.Relative.Native.Signed.Fusion.Hulls
end
