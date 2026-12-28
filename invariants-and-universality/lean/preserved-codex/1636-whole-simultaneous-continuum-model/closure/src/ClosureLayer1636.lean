import ClosureRoot1636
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
namespace Closure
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
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}
open Heisenberg (Exponent)
variable {R : Point G → Point H → Prop}
open Envelope (Cong congD)
open Normalized (Regular Internal)
open Heisenberg (Twist null col both row)
open Summands (compose)
variable {X' Y' A' B' : GroupCode V} {R : Presentation V D.carrier}
variable {P₄ : Presentation V X'.carrier} {P₅ : Presentation V Y'.carrier}
variable {T : Twist (null G H)} {P₆ : Presentation V T.H.carrier}

theorem base (c : Character.Factors V) (m : Splice.Package V) :
    ∃ A : Layer V, Supplies A.P c.R ∧ Supplies A.P c.Q ∧ Supplies A.P c.P ∧ Supplies A.P m.P := by
  let J : Layer V := ⟨m.U.H,m.U.P,m.U.comm,m.U.law,closed m.U.closed⟩
  obtain ⟨A,_,a⟩ := grow J m.swap m.law (fun _ _ _ h _ => Renders.by_input h m.record)
  obtain ⟨B,b,x⟩ := supplement A c.x c.n c.cx
  obtain ⟨C,k,y⟩ := supplement B c.y c.m c.cy
  obtain ⟨D,l,z⟩ := grow C c.s c.l (fun _ _ s j u =>
    roots s c m ((j.trans k).trans x) (j.trans y) u (((j.trans k).trans b).trans a)
      c.s c.l c.root)
  exact ⟨D,(l.trans k).trans x,l.trans y,z,((l.trans k).trans b).trans a⟩

theorem renders (u : Displays V) (d : Abelian D) (l : Law R) (v : BorelFunctions.Roots R) :
    ∃ A : Layer V, Supplies A.P R := by
  obtain ⟨c⟩ := Character.factors u
  obtain ⟨m⟩ := Splice.package u
  obtain ⟨A,x,y,z,h⟩ := base c m
  obtain ⟨B,_,f⟩ := grow A d l (fun _ _ s j _ =>
    roots s c m (j.trans x) (j.trans y) (j.trans z) (j.trans h) d l v)
  exact ⟨B,f⟩

def Receives (D : GroupCode V) :=
  ∀ X : GroupCode V, Abelian X → V.AtMost X.carrier (V.power V.omega) →
    ∃ p : Arrow X D, Function.Injective p.val

theorem large (u : Displays V) : ∃ A : Layer V, Receives A.H := by
  obtain ⟨D,R,d,v,l,h⟩ := BorelFunctions.output V
  obtain ⟨A,p,s,_,e⟩ := renders u d l v
  refine ⟨A,?_⟩
  intro X x k
  obtain ⟨_,a,i⟩ := h X x k
  let f := Arrow.ofMap a
  have j : Function.Injective f.val := fun x y b =>
    Point.ext (i _ _ x.mem y.mem (congrArg Point.v b))
  exact ⟨compose f s,(Function.LeftInverse.injective (f:=s.val) (g:=p.val) e).comp j⟩

end Closure
end Interval
end IU1636.Relative
