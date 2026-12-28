import OperationDecode1636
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

theorem coordinate (u : Family V Z E) (k : V.Map f Z B)
    (m : ∀ t, V.mem t B → V.Map t (size V b a).next.val r.R)
    (o : ∀ i, V.mem i (size V b a).next.val →
      Bits V.toSets Z E D.PP.K (fun t => V.app (V.app f t) i))
    (l : V.mem i V.omega) :
    Sample D.PP Z E (fun t => Point.read D.B.H (V.ev (decode D a (V.ev f t)) i)) := by
  simp only [at_decode _ _ _ l,Point.read_v,one]
  by_cases j : V.mem i (size V b a).next.val
  · simp only [ite_eq_left j]
    apply Law.read
    have h (t) (g : V.mem t Z) : V.ev (V.ev f t) i = V.app (V.app f t) i := by
      rw [ev_map k g,ev_map (m _ (k.2 _ g).1) j]
    refine D.PP.decoded u (fun t => ((DF.const _ f).ev t).ev (DF.const _ _))
      (fun t g => r.std.2.1 _ (ev_mem (m _ (ev_mem k g)) j)) ?_
    intro y w
    obtain ⟨L,p,z⟩ := o i j y w
    exact ⟨L,p,fun t g => by dsimp only;rw [h t g];exact z _ g⟩
  simp only [ite_eq_right j]
  exact D.PP.const u D.B.H.unit_mem

theorem bits (ha : V.mem a A) (u : Discrete.Sigma V.toSets Z E) (k : V.Map f Z B)
    (m : ∀ t, V.mem t B → V.Map t (size V b a).next.val r.R)
    (o : ∀ i, V.mem i (size V b a).next.val →
      Bits V.toSets Z E D.PP.K (fun t => V.app (V.app f t) i))
    (e : ∀ x, V.mem x B → V.app g x = result D a x) :
    Bits V.toSets Z E D.PP.K (fun t => V.app g (V.app f t)) := by
  have j := Discrete.family u
  have w := D.measurable (α:=fun t => decode D a (V.ev f t)) ha j
    (fun t => decodeD D (DF.const _ _) ((DF.const _ _).ev t))
    (fun _ l => coordinate r j k m o l)
  intro i l
  obtain ⟨L,p,z⟩ := w.2.2 i l
  refine ⟨L,p,fun t h => ?_⟩
  dsimp only
  rw [e _ (k.2 _ h).1,←ev_map k h]
  exact z t h
end Codec

end Operation
end Interval
end IU1636.Relative
