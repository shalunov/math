import EssentialPlane1636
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
namespace Essential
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

namespace Ambient
variable (A : Ambient G) (C : Circle V)
theorem factor {b : Bilinear C.G G A.K} (h : A.Exact C b)
    (d : Abelian D) (v : Divisible D) (w : Bilinear C.G G D) :
    ∃ q : Arrow A.K D, ∀ t x, q.val (b.val t x) = w.val t x := by
  obtain ⟨_,m,e⟩ := extend_graph A.comm d v (A.pairsD C w) (A.plane C w) (A.single_pair C w)
  let q := Arrow.ofMap m
  refine ⟨q,?_⟩
  intro t x
  obtain ⟨n,u,l,_,rfl,_⟩ := full C t t
  obtain ⟨z,a⟩ := A.div _ u (A.p.val x)
  have k : q.val (A.q.val z) = w.val (root C n u) x :=
    Point.ext ((ev_map m.1 (A.q.val z).mem).symm.trans
      (e _ _ ⟨n,u,z,x,rfl,a,by rw [unit_eq C u]⟩))
  have r := (Residue.left b x).pow (root C n u) l
  change b.val _ _ = power (b.val _ _) _ at r
  rw [r,q.pow,h n u x z a,k]
  exact ((Residue.left w x).pow _ _).symm
end Ambient

def Covers (b : Bilinear C.G G H) :=
  ∀ D : GroupCode V, Abelian D → Divisible D → ∀ w : Bilinear C.G G D,
    ∃ q : Arrow H D, ∀ t x, q.val (b.val t x) = w.val t x

theorem cover (C : Circle V) (B : Sparse.Sum C.G (V.power V.omega))
    (g : Abelian G) (c : Clear G) (l : V.AtMost G.carrier (V.power V.omega)) :
    ∃ b : Bilinear C.G G B.H, Covers (C:=C) b := by
  obtain ⟨A⟩ := ambient g c l
  obtain ⟨b,h⟩ := A.fractions C
  obtain ⟨p,t⟩ := separates (C:=C) B A.comm A.bound
  obtain ⟨L,⟨r⟩⟩ := Cosets.restrict (tor A.comm)
  refine ⟨Residue.post b p,?_⟩
  intro D d v w
  obtain ⟨q,e⟩ := A.factor C h d v w
  obtain ⟨s,u⟩ := through B.abelian d v (Summands.compose r.toArrow p)
    (Summands.compose r.toArrow q) (fun x k => (congrArg q.val (t _ (r.mem x) k)).trans q.one)
  refine ⟨s,?_⟩
  intro z x
  have a : Tor (b.val z x) := TorsionPairs.tor_map (Residue.left b x) (all_circle C _)
  have o := u (Point.read L (b.val z x).v)
  change s.val (p.val (r.val _)) = q.val (r.val _) at o
  rw [r.back a] at o
  exact o.trans (e _ _)
end Essential
end Interval
end IU1636.Relative
