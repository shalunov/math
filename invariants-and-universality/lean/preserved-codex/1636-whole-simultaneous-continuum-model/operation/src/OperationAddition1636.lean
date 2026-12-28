import OperationPlot1636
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

theorem additive (ha : V.mem a A) (l : V.mem i (size V b a).next.val)
    (m : V.Map x (size V b a).next.val r.R) (n : V.Map y (size V b a).next.val r.R)
    (t : V.Map z (size V b a).next.val r.R)
    (k : AddAt V.toSets (size V b a).next.val i x y z r.M) :
    result D a z = V.productAt r.M (result D a x) (result D a y) := by
  have eq : D.out a (decode D a z) = D.out a (decode D a x) * D.out a (decode D a y) := by
    apply D.multilinear ha l
    · obtain ⟨u,α⟩ := r.along (m.2 _ l).1
      obtain ⟨v,β⟩ := r.along (n.2 _ l).1
      have γ : V.ev z i = D.PP.put (u*v).v := by
        rw [ev_map t l,k.1,←α,←β,r.times]
      rw [recover D l γ,recover D l ((ev_map m l).trans α.symm),
        recover D l ((ev_map n l).trans β.symm),Point.read_v,Point.read_v,Point.read_v]
    intro j h e
    obtain ⟨g,q⟩ := k.2 j h e
    have b' := V.omega_ord.1 _ (size V b a).next.nat _ h
    simp only [at_decode D _ _ b',one,ite_eq_left h,ev_map m h,ev_map n h,ev_map t h,
      ←g,←q,and_self]
  unfold result
  rw [eq,r.times]

theorem borel (ha : V.mem a A) (m : ∀ t, V.mem t B ↔ V.Map t (size V b a).next.val r.R)
    (h : V.Map g B r.R) (e : ∀ t, V.mem t B → V.app g t = result D a t) :
    BorelOp V.toSets r.R r.M D.PP.K (size V b a).next.val B g := by
  refine ⟨h,?_,fun _ _ _ σ k o => bits r ha σ k (fun t => (m t).mp) o e⟩
  intro i l x y z u v w p
  rw [e _ u,e _ v,e _ w]
  exact additive r ha l ((m _).mp u) ((m _).mp v) ((m _).mp w) p
end Codec

end Operation
end Interval
end IU1636.Relative
