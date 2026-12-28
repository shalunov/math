import OperationArity1636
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

structure Context (V : ZFCModel.{0}) (A N S U X M b s d p : V.obj) : Prop where
  diagram : Diagram V.toSets A N S X M s d p
  arity : Arity V A N b
  bound : V.AtMost U V.omegaTwo
  axis : ∀ i, V.mem i S → Axis V U X M i

namespace Context
variable (ctx : Context V A N S U X M b s d p) (ha : V.mem a A)
include ctx ha

theorem row : V.Map (V.app s a) (V.app N a) S ∧
    ArrowTable V.toSets X M (V.app s a) (V.app d a) (V.app N a) (V.app p a) :=
  ctx.diagram.2.2.2.2.2.2.2 a ha

theorem slot (i₀ : V.mem i (size V b a).next.val) :
    src V s a i = V.app (V.app s a) i := by
  rw [src,ctx.diagram.2.2.2.1.eq ha]
  exact ev_map (ctx.row ha).1 (by rwa [ctx.arity _ ha])

theorem slot_mem (i₀ : V.mem i (size V b a).next.val) : V.mem (src V s a i) S := by
  rw [ctx.slot ha i₀]
  exact ((ctx.row ha).1.2 _ (by rwa [ctx.arity _ ha])).1

theorem dest : V.mem (V.ev d a) S := ev_mem ctx.diagram.2.2.2.2.1 ha

theorem carrier (i₀ : V.mem i (size V b a).next.val) :
    V.ev (profile V X s a) i = V.app X (V.app (V.app s a) i) := by
  rw [Network.at_profile X (V.omega_ord.1 _ (size V b a).next.nat _ i₀),
    ctx.diagram.2.1.eq (ctx.slot_mem ha i₀),ctx.slot ha i₀]

theorem args : Args V U X b s a x ↔ Inputs V.toSets X (V.app s a) (V.app N a) x := by
  unfold Inputs
  rw [ctx.arity _ ha]
  constructor
  · intro t
    refine ⟨⟨U,t.1⟩,fun i j => ?_⟩
    rw [←ctx.carrier ha j,←ev_map t.1 j]
    exact t.2 i j
  rintro ⟨⟨B,m⟩,t⟩
  have h (i) (j : V.mem i (size V b a).next.val) :
      V.mem (V.ev x i) (V.ev (profile V X s a) i) := by
    rw [ev_map m j,ctx.carrier ha j]
    exact t i j
  refine ⟨⟨m.1,fun i j => ⟨?_,(m.2 _ j).2⟩⟩,h⟩
  have w := h i j
  rw [ev_map m j,Network.at_profile _ (V.omega_ord.1 _ (size V b a).next.nat _ j)] at w
  exact (ctx.axis _ (ctx.slot_mem ha j)).1 _ w
end Context

end Operation
end Interval
end IU1636.Relative
