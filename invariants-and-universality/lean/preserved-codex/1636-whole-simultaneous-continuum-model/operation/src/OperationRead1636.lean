import OperationContext1636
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
namespace Operation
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
open FiniteForm (Axis Form Word Aligned Pool Input pooled feed)
open Discrete (Words Action)
variable {h g c b B₀ R₀ F₀ S₀ : V.obj}
open Network (Machine profile size src op Args)
open Discrete (Total AbelianOn Bundle Placed StandardAbelian)
variable {N O L₀ Λ Θ Γ η ξ φ μ υ : V.obj}
variable {D : Machine V A b} {r : Realization (G:=D.B.H) D.PP}
variable {n : V.obj}

namespace Context
variable (ctx : Context V A N S U X M b s d p)
include ctx

theorem table (j : V.mem i S) :
    V.Map (V.ev M i) (cross V (V.ev X i) (V.ev X i)) (V.ev X i) := by
  obtain ⟨_,o,I,t⟩ := ctx.diagram.2.2.2.2.2.2.1 _ j
  rw [ctx.diagram.2.1.eq j,ctx.diagram.2.2.1.eq j]
  exact Language.table_map.mp t.1.1

theorem at_mul (j : V.mem i S) (m : V.mem x (V.ev X i)) (n : V.mem y (V.ev X i)) :
    V.ev (V.ev M i) (V.ordered x y) = V.productAt (V.app M i) x y := by
  rw [ev_map (ctx.table j) (pair_mem m n),ctx.diagram.2.2.1.eq j]
  rfl

variable (ha : V.mem a A)
include ha

theorem at_op (t : Args V U X b s a x) :
    op V p a x = V.app (V.app p a) x ∧ V.mem (op V p a x) (V.ev X (V.ev d a)) := by
  obtain ⟨B,e,m,_⟩ := (ctx.row ha).2
  have v := (e x).mpr ((ctx.args ha).mp t)
  rw [Network.op,ctx.diagram.2.2.2.2.2.1.eq ha,ev_map m v,ctx.diagram.2.1.eq (ctx.dest ha),
    ev_map ctx.diagram.2.2.2.2.1 ha]
  exact ⟨rfl,(m.2 x v).1⟩

theorem coord (t : Args V U X b s a x) (l : V.mem i (size V b a).next.val) :
    V.mem (V.ev x i) (V.ev X (src V s a i)) := by
  have e := t.2 i l
  rw [ctx.diagram.2.1.eq (ctx.slot_mem ha l),ctx.slot ha l,←ctx.carrier ha l]
  exact e

theorem aligned (l : V.mem i (size V b a).next.val)
    (t : Args V U X b s a x) (v : Args V U X b s a y) (w : Args V U X b s a z)
    (h : Aligned V (profile V M s a) (size V b a).next.val i x y z) :
    AddAt V.toSets (V.app N a) i x y z (V.app M (V.app (V.app s a) i)) := by
  rw [ctx.arity _ ha,←ctx.slot ha l]
  constructor
  · rw [←ev_map t.1 l,←ev_map v.1 l,←ev_map w.1 l,←ctx.at_mul (ctx.slot_mem ha l)
      (ctx.coord ha t l) (ctx.coord ha v l),h.1,
      Network.at_profile M (V.omega_ord.1 _ (size V b a).next.nat _ l)]
  intro j e k
  rw [←ev_map t.1 e,←ev_map v.1 e,←ev_map w.1 e]
  exact h.2 _ e k
end Context

end Operation
end Interval
end IU1636.Relative
