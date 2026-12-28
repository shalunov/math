import OperationRead1636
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

theorem interpret (ctx : Context V A N S U X M b s d p) :
    Network.Diagram V A S U X M b s d p := by
  refine ⟨ctx.bound,ctx.axis,fun _ j _ l => ctx.slot_mem j l,
    fun _ j => ctx.dest j,fun _ j _ t => (ctx.at_op j t).2,?_⟩
  intro a j i h x y z l m n w
  obtain ⟨B,e,_,v⟩ := (ctx.row j).2
  have k := v i (by rwa [ctx.arity a j]) x y z
    ((e x).mpr ((ctx.args j).mp l)) ((e y).mpr ((ctx.args j).mp m))
    ((e z).mpr ((ctx.args j).mp n)) (ctx.aligned j h l m n w)
  rw [ctx.at_mul (ctx.dest j) (ctx.at_op j l).2 (ctx.at_op j m).2,
    (ctx.at_op j l).1,(ctx.at_op j m).1,(ctx.at_op j n).1,ev_map ctx.diagram.2.2.2.2.1 j]
  exact k

theorem context (c : V.Equinum (V.power V.omega) V.omegaTwo)
    (u : Arity V A N b) (q : Diagram V.toSets A N S X M s d p) :
    ∃ U, Context V A N S U X M b s d p := by
  obtain ⟨U,h,t⟩ := sort_space c q
  exact ⟨U,q,u,h,t⟩

end Operation
end Interval
end IU1636.Relative
