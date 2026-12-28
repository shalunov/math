import OperationTables1636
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

def spot (D : Machine V A b) (R : Network.Records D.T D.C D.P S U X M b s d p)
    (i x : V.obj) := D.PP.put (D.embed R i x).v

theorem spotD : Binary V (spot D R) := fun i x => D.PP.encode (D.embedD R i x).val

theorem spot_mem (i x : V.obj) : V.mem (spot D R i x) r.R :=
  (r.domain _).mpr ⟨_,Point.mem _,rfl⟩

include ctx in
theorem place : ∃ L h, Bundle V.toSets S X L ∧ Placed V.toSets S X M L r.R r.M h ∧
    ∀ i, V.mem i S → ∀ x, V.mem x (V.app X i) → V.app h (V.ordered i x) = spot D R i x := by
  obtain ⟨L,l⟩ := Discrete.bundle ctx.diagram.2.1
  obtain ⟨h,m,f⟩ := V.func L r.R (fun z => spot D R (π₀ V z) (π₁ V z))
    (spotD R (fieldDF _ false (DF.input _)) (fieldDF _ true (DF.input _)))
    (fun _ _ => spot_mem r R _ _)
  have e (i) (j : V.mem i S) (x) (t : V.mem x (V.app X i)) :
      V.app h (V.ordered i x) = spot D R i x := by
    have z := Discrete.cell l j t
    rw [←ev_map m z,f _ z,π₀_pair,π₁_pair]
  refine ⟨L,h,l,⟨m,?_⟩,e⟩
  intro i j x y α β
  have v (x) (t : V.mem x (V.app X i)) : V.mem x (V.ev X i) := by rwa [ctx.diagram.2.1.eq j]
  have u := v x α
  have w := v y β
  have a := ev_mem (ctx.table j) (pair_mem u w)
  rw [ctx.at_mul j u w,ctx.diagram.2.1.eq j] at a
  rw [e i j x α,e i j y β,e i j _ a]
  unfold spot
  constructor
  · intro eq
    exact D.injective R j u w (Point.ext (D.PP.injective (Point.mem _) (Point.mem _) eq))
  rw [←ctx.at_mul j u w,D.times R j u w,r.times]
end Codec

end Operation
end Interval
end IU1636.Relative
