import SkewProduct1636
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
namespace Skew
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
open Summands (Linear Into)

theorem general {X M D T o w J : V.obj} (a : Discrete.Accepts V.toSets D T)
    (s : Conjugation.GroupOn V.toSets D T o J) (b : Exact V.toSets X M D T o w) :
    General V.toSets X M D T w := by
  intro Y N p I U E j K f u v h l m z
  obtain ⟨r,⟨r₁,r₂,r₃⟩,i⟩ := (Conjugation.embedding_iff (Conjugation.group v.1)
    (Conjugation.group s)).mp (a _ _ _ _ v l)
  have e : Into V.toSets U E D T r := ⟨r₁,i,r₃⟩
  obtain ⟨g,n,t⟩ := Summands.change_output m e u.1 u.1
  have d : Alt V.toSets Y o g := by
    intro x k
    exact (t _ _ k k).trans ((congrArg (V.app r) (z _ k)).trans r₂)
  obtain ⟨q,y,x⟩ := b _ _ _ _ g u h n d
  exact ⟨q,r,y,e,fun _ _ i j => (x _ _ i j).trans (t _ _ i j)⟩

theorem transport (s : Realization P₁) (r : Realization P₃)
    (w : Bilinear G G D') (b : w.Borel P₁ P₁ P₃) (a : Encompasses w) :
    ∃ f, Table V.toSets s.R r.R P₁.K P₃.K f ∧ Linear V.toSets s.R s.M s.R s.M r.R r.M f ∧
      Alt V.toSets s.R (P₃.put D'.id) f ∧ Exact V.toSets s.R s.M r.R r.M (P₃.put D'.id) f := by
  obtain ⟨u,p,t,e⟩ := Summands.encode s r w b
  refine ⟨u,p,t,?_,?_⟩
  · intro x h
    obtain ⟨y,rfl⟩ := s.along h
    rw [e,a.1]
    rfl
  intro Y N i I f y h l j
  let U := Conjugation.group y.1
  obtain ⟨v,m⟩ := Summands.decode (G:=U) (H:=U) r l
  have o (x) : v.val x x = 1 := Point.ext
    (P₃.injective (Point.mem _) D'.unit_mem ((m x x).trans (j _ x.mem)))
  obtain ⟨q,x,n⟩ := a.2 U (Discrete.abelian y) h v o
  obtain ⟨q',q₁,q₂⟩ := Summands.into s q x
  refine ⟨_,q₁,?_⟩
  intro i j hi hj
  let x : Point U := ⟨_,hi⟩
  let y : Point U := ⟨_,hj⟩
  change V.productAt u (V.app q' x.v) (V.app q' y.v) = V.productAt f x.v y.v
  rw [q₂,q₂,e,n,m]

def Hosts (V : Sets.{0}) :=
  ∃ X M o I K D T p J L w, Discrete.StandardAbelian V X M o I K ∧
    Discrete.StandardAbelian V D T p J L ∧ Discrete.Accepts V D T ∧
    Table V X D K L w ∧ Linear V X M X M D T w ∧ Alt V X p w ∧
    Exact V X M D T p w ∧ General V X M D T w

theorem hosts (c : V.Equinum (V.power V.omega) V.omegaTwo) (d : Displays V) : Hosts V.toSets := by
  obtain ⟨D,P,a,v,l,u⟩ := BorelFunctions.output V
  obtain ⟨L,e⟩ := Guest.universal d a v l
  obtain ⟨G,Q,w,g,m,h,j⟩ := product c a v.div l L e
  obtain ⟨s⟩ := realize m
  obtain ⟨r⟩ := realize l
  obtain ⟨f,t,b,z,k⟩ := transport s r w h j
  have p := Summands.realize_output r u
  exact ⟨_,_,_,_,_,_,_,_,_,_,f,s.abelian g,r.abelian a,p,t,b,z,k,general p r.group k⟩
end Skew
end Interval
end IU1636.Relative
