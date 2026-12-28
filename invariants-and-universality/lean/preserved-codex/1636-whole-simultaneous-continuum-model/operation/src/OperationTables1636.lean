import OperationAddition1636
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

def Coded (a g : V.obj) :=
  ∃ B, (∀ t, V.mem t B ↔ V.Map t (size V b a).next.val r.R) ∧ V.Map g B r.R ∧
    ∀ t, V.mem t B → V.ev g t = result D a t

theorem codedD {a g : 𝒳 → V.obj} (u : DF 𝒞 a) (v : DF 𝒞 g) :
    DP 𝒞 (fun t => Coded r (a t) (g t)) := by
  apply DP.some
  apply DP.both
  · apply DP.every
    exact (DP.mem (DF.here _) DF.here1).iff
      (DP.graph (DF.here _) (DN.read ((DF.const _ b).ev u.up.up)).next (DF.const _ _))
  apply DP.both (DP.graph v.up (DF.here _) (DF.const _ _))
  apply DP.every
  exact (DP.mem (DF.here _) DF.here1).imp
    (DP.eq (v.up.up.ev (DF.here _)) (resultD D u.up.up (DF.here _)))

theorem tables (o : Arity V A N b) :
    ∃ T, Tables V.toSets A N r.R r.M D.PP.K T ∧
      ∀ a, V.mem a A → ∀ x, V.Map x (V.app N a) r.R → V.app (V.app T a) x = result D a x := by
  obtain ⟨Q,m⟩ := V.defineRel A (Pool V (Pool V V.omega r.R) r.R) (Coded r)
    (codedD r DF.here1 (DF.here _))
  obtain ⟨T,t,h⟩ := select m (by
    intro a _
    obtain ⟨B,y⟩ := V.map_space (size V b a).next.val r.R
    obtain ⟨g,k,e⟩ := V.func B r.R (result D a)
      (resultD D (DF.const _ _) (DF.input _)) (fun _ _ => typed D r _ _)
    exact ⟨g,pooled (fun _ p => pooled (V.omega_ord.1 _ (size V b a).next.nat) ((y _).mp p)) k,
      B,y,k,e⟩)
  refine ⟨T,⟨⟨_,t⟩,?_⟩,?_⟩
  · intro a j
    obtain ⟨B,y,k,e⟩ := h _ j
    rw [o a j]
    exact ⟨B,y,borel r j y k (fun _ p => (ev_map k p).symm.trans (e _ p))⟩
  intro a j x u
  obtain ⟨B,y,k,e⟩ := h _ j
  rw [o _ j] at u
  have p := (y _).mpr u
  exact (ev_map k p).symm.trans (e _ p)
end Codec

end Operation
end Interval
end IU1636.Relative
