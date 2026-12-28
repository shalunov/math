import RelayNameRows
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

def nextRecord (c : Collapse V H A U f forms)
    (d : Cross.Stage V P L T D₀ X Y b) (R a τ N : V.obj) :=
  ∃ K, successorRows c d R a τ K ∧ namesRows V A f Y K N

theorem next_record (c : Collapse V H A U f forms)
    {d : Cross.Stage V P L T D₀ X Y b}
    {N' K' J' C' : V.obj} (o : Mounted d N' K' J' C') (R a τ : V.obj) :
    ∃ N, nextRecord c d R a τ N := by
  obtain ⟨K,b⟩ := successor_rows c o R a τ
  obtain ⟨N,u⟩ := name_rows c Y K
  exact ⟨_,_,b,u⟩

theorem nextRecord.visible {c : Collapse V H A U f forms}
    {d : Cross.Stage V P L T D₀ X Y b} (l : nextRecord c d R a τ N)
    (g : Generic (internalOrder d.it.orderOn) G)
    (h : LocalFilter V (V.app f Q) (V.app f L) U I)
    (v : Visible (checkInclusion d.site (d.before g)) ((d.before g).name τ) I)
    (W : Stock (d.world g)) :
    let J := raisedFilter V A R L a (pullLocal V A f I) (d.world g)
        (localValue (checkInclusion d.site (d.before g)) ((d.before g).name τ) f) (d.active g W)
    Visible (checkInclusion (Cross.graph (cut_order d.it.orderOn d.right)) (d.after g))
      ((d.after g).name N) (ownFilter V A f J) := by
  intro J
  obtain ⟨K,r,u⟩ := l
  have v' := r g _ (show Visible _ _ (ownFilter V A f (pullLocal V A f I)) from
    (pulled_filter c h).symm ▸ v) W
  let M := Cross.graph (cut_order d.it.orderOn d.right)
  have w : namesRows V A f M.carrier K N := by
    unfold M
    rw [graph_carrier]
    exact u
  exact rows_visible w (d.after g) v'

end IU13B2.Dyadic.InternalTree.Loom
