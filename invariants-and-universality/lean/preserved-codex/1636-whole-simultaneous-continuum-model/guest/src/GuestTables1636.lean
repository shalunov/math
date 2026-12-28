import GuestUniversal1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Guest
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}
open TorsionPairs (Tor tor)
variable {B' : Sparse.Sum G I} {p' : Presentation V D.carrier} {i₁ i₂ i₃ : V.N}
open TorsionPairs (All)
open Rational (Clear through div_sum proj powers kernel equalizer)
variable {B₁ : Sparse.Sum C.G I} {T₁ : Circle V} {B₂ : Sparse.Sum T₁.G I}
open Rational (Dual)
open BorelFunctions (idArrow)
variable {R₁ : Rational.Line V}
open Resolution (Choice)
variable {R : Resolution.Cover V} {x₁ y₁ z₁ : Point R.F} {x₂ y₂ z₂ : Point R.K}
variable {Y' : Dual R.K G} {w : Bilinear G G D}
variable {c : Choice R G} {P₄ : Presentation V Y'.H.carrier}
  {P₅ : Presentation V R.F.carrier} {P₆ : Presentation V R.K.carrier}
open Normalized (Extension along along_at)
variable {E' : Extension R Y' w p'}
variable {B : Sparse.Sum R.F I} {N : Sparse.Sum R.K I} {U : Sparse.Sum R.L.H I}
variable {f : Arrow G H} {q : Cosets.Quot (f.image (whole G)) T'}

open Summands (Linear Into)

def Exact (V : Sets.{0}) (X M D T w : V.obj) :=
  ∀ Y N i I Z L j J f, Discrete.AbelianOn V Y N i I → Discrete.AbelianOn V Z L j J →
    V.AtMost Y (V.power V.omega) → V.AtMost Z (V.power V.omega) → Linear V Y N Z L D T f →
    ∃ q r, Into V Y N X M q ∧ Into V Z L X M r ∧
      ∀ x y, V.mem x Y → V.mem y Z → V.productAt w (V.app q x) (V.app r y) = V.productAt f x y

def General (V : Sets.{0}) (X M D T w : V.obj) :=
  ∀ Y N i I Z L j J U E p K f,
    Discrete.AbelianOn V Y N i I → Discrete.AbelianOn V Z L j J → Discrete.AbelianOn V U E p K →
    V.AtMost Y (V.power V.omega) → V.AtMost Z (V.power V.omega) →
    V.AtMost U (V.power V.omega) → Linear V Y N Z L U E f →
    ∃ q r s, Into V Y N X M q ∧ Into V Z L X M r ∧ Into V U E D T s ∧
      ∀ x y, V.mem x Y → V.mem y Z →
        V.productAt w (V.app q x) (V.app r y) = V.app s (V.productAt f x y)

theorem general {X M D T w : V.obj} (a : Discrete.Accepts V.toSets D T)
    (b : Exact V.toSets X M D T w) : General V.toSets X M D T w := by
  intro Y N i I Z L j J U E p K f u v t h k l m
  obtain ⟨s,e⟩ := a _ _ _ _ t l
  obtain ⟨g,n,o⟩ := Summands.change_output m (g:=s) e u.1 v.1
  obtain ⟨q,r,y,z,x⟩ := b _ _ _ _ _ _ _ _ g u v h k n
  exact ⟨q,r,s,y,z,e,fun _ _ i j => (x _ _ i j).trans (o _ _ i j)⟩

theorem transport (s : Realization P₁) (r : Realization P₃)
    (w : Bilinear G G D') (b : w.Borel P₁ P₁ P₃) (a : Represents w) :
    ∃ f, Table V.toSets s.R r.R P₁.K P₃.K f ∧ Linear V.toSets s.R s.M s.R s.M r.R r.M f ∧
      Exact V.toSets s.R s.M r.R r.M f := by
  obtain ⟨u,p,t,e⟩ := Summands.encode s r w b
  refine ⟨u,p,t,?_⟩
  intro Y N i I Z L j J f y z h k l
  let U := Conjugation.group y.1
  let W := Conjugation.group z.1
  obtain ⟨v,m⟩ := Summands.decode (G:=U) (H:=W) r l
  obtain ⟨q,g,x,o,n⟩ := a U W (Discrete.abelian y) (Discrete.abelian z) h k v
  obtain ⟨q',q₁,q₂⟩ := Summands.into s q x
  obtain ⟨g',g₁,g₂⟩ := Summands.into s g o
  refine ⟨_,_,q₁,g₁,?_⟩
  intro i j hi hj
  let x : Point U := ⟨_,hi⟩
  let y : Point W := ⟨_,hj⟩
  change V.productAt u (V.app q' x.v) (V.app g' y.v) = V.productAt f x.v y.v
  rw [q₂,g₂,e,n,m]

def Hosts (V : Sets.{0}) :=
  ∃ X M o I K D T p J L w, Discrete.StandardAbelian V X M o I K ∧
    Discrete.StandardAbelian V D T p J L ∧ Discrete.Accepts V D T ∧
    Table V X D K L w ∧ Linear V X M X M D T w ∧ Exact V X M D T w ∧ General V X M D T w

theorem hosts (c : V.Equinum (V.power V.omega) V.omegaTwo) (d : Displays V) :
    Hosts V.toSets ∧ IntegralForms.GroupHost V.toSets := by
  obtain ⟨D,P,a,v,l,u⟩ := BorelFunctions.output V
  obtain ⟨L,e⟩ := universal d a v l
  obtain ⟨G,Q,w,g,m,h,j⟩ := diagonal L e
  obtain ⟨s⟩ := realize m
  obtain ⟨r⟩ := realize l
  obtain ⟨f,t,b,k⟩ := transport s r w h j
  have p := Summands.realize_output r u
  have o : Receives D := fun _ x y => u _ x (IU16410.ZFCModel.trans y (sym_bound c))
  refine ⟨⟨_,_,_,_,_,_,_,_,_,_,f,s.abelian g,r.abelian a,p,t,b,k,general p k⟩,
    IntegralForms.transfer c g g a v.div o m m l w h ?_⟩
  intro Y i n x
  have y := IU16410.ZFCModel.trans n (sym_bound c)
  exact j Y Y i i y y x
end Guest
end Interval
end IU1636.Relative
