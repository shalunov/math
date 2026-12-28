import OperationPlace1636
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

namespace Codec
variable {D : Machine V A b} (r : Realization (G:=D.B.H) D.PP)
  (ctx : Context V A N S U X M b s d p) (R : Network.Records D.T D.C D.P S U X M b s d p)

include ctx in
theorem matching (j : V.mem a A) (o : Inputs V.toSets X (V.app s a) (V.app N a) x)
    (e : ∀ i, V.mem i S → ∀ x, V.mem x (V.app X i) → V.app h (V.ordered i x) = spot D R i x) :
    ∃ y, V.Map y (V.app N a) r.R ∧
      (∀ i, V.mem i (V.app N a) → V.app y i =
        V.app h (V.ordered (V.app (V.app s a) i) (V.app x i))) ∧
      result D a y = V.app h (V.ordered (V.app d a) (V.app (V.app p a) x)) := by
  have t := (ctx.args j).mpr o
  obtain ⟨y,m,v⟩ := V.func (V.app N a) r.R (fun i => spot D R (src V s a i) (V.ev x i))
    (spotD R ((DF.const _ _).ev (DF.input _)) ((DF.const _ _).ev (DF.input _)))
    (fun _ _ => spot_mem r R _ _)
  refine ⟨y,m,?_,?_⟩
  · intro i l
    have k := (ctx.row j).1.2 i l
    have g : V.mem i (size V b a).next.val := by rwa [←ctx.arity a j]
    rw [e _ k.1 _ (o.2 i l),←ev_map m l,v _ l,ctx.slot j g,ev_map t.1 g]
  have k := ctx.at_op j t
  have i := ctx.dest j
  have z : V.mem (op V p a x) (V.app X (V.ev d a)) := by
    rw [←ctx.diagram.2.1.eq i]
    exact k.2
  rw [←ev_map ctx.diagram.2.2.2.2.1 j,←k.1,e _ i _ z,result]
  rw [D.commutes R j t (y:=decode D a y) (fun l g =>
    recover D g (v _ (by rwa [ctx.arity a j])))]
  rfl
end Codec

end Operation
end Interval
end IU1636.Relative
