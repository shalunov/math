import OperationLanguage1636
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

def Arity (V : ZFCModel.{0}) (A N b : V.obj) :=
  ∀ a, V.mem a A → V.app N a = (size V b a).next.val

theorem arity (u : Signature V.toSets A N) : ∃ b, Arity V A N b := by
  obtain ⟨r,h⟩ := V.defineRel A V.omega (fun a i => V.ev N a = V.succ i)
    (DP.eq ((DF.const _ _).ev DF.here1) (DF.here _).succ)
  obtain ⟨b,m,e⟩ := select h (by
    intro a j
    let x : V.N := ⟨_,(u.2.1.2 _ j).1⟩
    have p : x ≠ 0 := fun v => u.2.2 _ j (congrArg IU16410.ZFCModel.N.val v)
    obtain ⟨y,s⟩ := x.pred.resolve_left p
    exact ⟨_,y.nat,(ev_map u.2.1 j).trans (congrArg IU16410.ZFCModel.N.val s)⟩)
  refine ⟨b,fun a j => ?_⟩
  have t := e _ j
  rw [ev_map u.2.1 j] at t
  change _ = V.succ (IU16410.ZFCModel.N.read V (V.ev b a)).val
  rw [ev_map m j,IU16410.ZFCModel.N.val_read _ (m.2 _ j).1,t]

theorem sort_space (c : V.Equinum (V.power V.omega) V.omegaTwo)
    (q : Diagram V.toSets A N S X M s d p) :
    ∃ U, V.AtMost U V.omegaTwo ∧ ∀ i, V.mem i S → Axis V U X M i := by
  have l := IU16410.ZFCModel.trans q.1 (sub_bound (inf_sub (inf_two V)))
  obtain ⟨U,u,h⟩ := common_space (φ:=V.ev X) (fun i => (DF.const _ X).ev i) l (by
    intro i a
    rw [q.2.1.eq a]
    exact IU16410.ZFCModel.trans (q.2.2.2.2.2.2.1 i a).1 (IU16410.small_of_equinum c))
  refine ⟨U,u,fun i a => ⟨h _ a,?_⟩⟩
  obtain ⟨_,o,J,y⟩ := q.2.2.2.2.2.2.1 i a
  rw [q.2.1.eq a,q.2.2.1.eq a]
  exact ⟨Conjugation.group y.1,rfl,rfl,Discrete.abelian y⟩

end Operation
end Interval
end IU1636.Relative
