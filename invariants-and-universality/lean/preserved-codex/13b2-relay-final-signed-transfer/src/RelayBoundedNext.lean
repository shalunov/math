import RelayAdvance
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

theorem bounded_next (c : Collapse V H A U f forms)
    {d : Cross.Stage V P L T D₀ X Y b}
    {N' K' J' C' : V.obj} (o : Mounted d N' K' J' C') (R a τ : V.obj) :
    ∃ K, boundedRows V A Y K ∧ successorRows c d R a τ K := by
  obtain ⟨N,h⟩ := successor_rows c o R a τ
  obtain ⟨K,k⟩ := V.relate A Y (V.env N) (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
  refine ⟨K,k.1,?_⟩
  intro G g I v W p m e j
  refine (h g I v W p m).trans ?_
  exact ⟨fun ⟨_,t,i⟩ => ⟨_,t,(k.2 _ _ m t.2).mpr i⟩,
    fun ⟨_,t,i⟩ => ⟨_,t,(k.2 _ _ m t.2).mp i⟩⟩

theorem trace_filter (h : LocalFilter V Q L A G) : Reading.Trace V A G = G := by
  ext p
  exact ⟨fun i => i.2, fun i => ⟨(h.inside _ i).1,i⟩⟩

theorem pull_filter (c : Collapse V H A U f forms) (h : LocalFilter V Q L A G) :
    pullLocal V A f (ownFilter V A f G) = G := by
  ext p
  exact ⟨fun i => (own_iff c i.1).mp i.2, fun i => ⟨(h.inside _ i).1,
    (own_iff c (h.inside _ i).1).mpr i⟩⟩

theorem Reindex.own_rows (w : Reindex V P L k χ H A U f D forms) (a₀ : V.mem a A)
    (u : Cut V P a Q) (h : LocalFilter V Q L A G) :
    LocalFilter V (V.app f Q) (V.app f L) U (ownFilter V A f G) :=
  (own_local w.pick.1.c w.high.transitive w.pick.1.dense (w.pick.1.cuts _ _ a₀ u).1
    w.pick.1.oldOrder).mpr (by rw [trace_filter h]; exact h)

theorem boundedRows.visible (h : boundedRows V A M.carrier N)
    (d : namesRows V A f M.carrier N τ) (g : Generic O (segment V G M.carrier)) :
    Visible (checkInclusion M g) (g.name τ) (ownFilter V A f (projectedHit V N G)) := by
  apply rows_visible d
  intro p _
  exact Set.ext_iff.mp (h.cut G).symm p

end IU13B2.Dyadic.InternalTree.Loom
