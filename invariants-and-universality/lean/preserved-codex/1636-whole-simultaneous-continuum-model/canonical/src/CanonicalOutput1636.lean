import CanonicalSum1636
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
namespace Canonical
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
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}
open Values (Output Engine)
open Heisenberg (Kills)
open Discrete (StandardAbelian AbelianOn)
variable {L : Rational.Line V} {E : Circle V} {O : Output V}
variable {D : GroupCode V} {R : Presentation V D.carrier}
variable {Y₀ L₀ K₀ N O₀ Λ J₀ g h v b c : V.obj}

variable (O : Output V) (r : Realization (G:=O.group) O.P)

theorem paired :
    Paired V.toSets O.F.H.carrier O.F.H.mul O.J.H.carrier O.J.H.mul r.R r.M := by
  obtain ⟨p,m,h⟩ := V.func O.group.carrier r.R O.P.put (O.P.encode (DF.input V))
    (fun x a => (r.domain _).mpr ⟨x,a,rfl⟩)
  have e (x) (a : V.mem x O.group.carrier) : V.app p x = O.P.put x :=
    (ev_map m a).symm.trans (h x a)
  have t (x : Point O.F.H) (u : Point O.J.H) :
      V.app p (V.ordered x.v u.v) = O.P.put (O.W.pair x u).v := e _ (O.W.pair x u).mem
  have b : V.Product O.F.H.carrier O.J.H.carrier O.group.carrier := by
    rw [show O.group.carrier = _ from O.W.carrier]
    exact cross_spec V _ _
  refine ⟨_,_,b,m,?_,?_,?_⟩
  · intro x y u v q
    exact O.P.injective u v ((e x u).symm.trans (q.trans (e y v)))
  · intro z u
    obtain ⟨x,g⟩ := r.along u
    exact ⟨x.v,x.mem,(e _ x.mem).trans g⟩
  intro x y u v a b c d
  let i : Point O.F.H := ⟨x,a⟩
  let j : Point O.F.H := ⟨y,b⟩
  let l : Point O.J.H := ⟨u,c⟩
  let k : Point O.J.H := ⟨v,d⟩
  change V.app p (V.ordered (i*j).v (l*k).v) =
    V.productAt r.M (V.app p (V.ordered i.v l.v)) (V.app p (V.ordered j.v k.v))
  rw [t,t,t,r.times,O.W.product]
  simp only [Heisenberg.null,mul_one]

theorem dx : DX V.toSets r.R r.M :=
  ⟨_,_,_,_,_,_,_,_,_,_,_,_,rationals O.Q,fractions O.A,sum O.F,sum O.J,paired O r⟩

end Canonical
end Interval
end IU1636.Relative
