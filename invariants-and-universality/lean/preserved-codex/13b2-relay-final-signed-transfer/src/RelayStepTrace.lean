import RelayMoveRecord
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

theorem below_prefix (h : V.sub i j) (k : Bank13B2.Prefix V p j q)
    (d : Bank13B2.Prefix V p i x) : Bank13B2.Prefix V q i x := by
  intro t
  rw [d,k]
  exact ⟨fun ⟨m,y,v,e,r⟩ => ⟨⟨m,y,v,e,h _ r⟩,y,v,e,r⟩,fun ⟨m,r⟩ => ⟨m.1,r⟩⟩

theorem step_trace (c : Collapse V H A U f forms)
    {d : Cross.Stage V P L T D₀ X Y b} (k : boundedRows V A Y K)
    (r : successorRows c d R a τ K)
    (g : Generic (internalOrder d.it.orderOn) G)
    (v : Visible (checkInclusion d.site (d.before g)) ((d.before g).name τ) (ownFilter V A f I))
    (W : Stock (d.world g))
    (h : LocalFilter V Q L A I)
    (l :
      let J := raisedFilter V A R L a (pullLocal V A f (ownFilter V A f I)) (d.world g)
        (localValue (checkInclusion d.site (d.before g)) ((d.before g).name τ) f) (d.active g W)
      followsAt V A U f Q R L p (pullLocal V A f (ownFilter V A f I)) J) :
    LocalFilter V R L A (projectedHit V K G) ∧ p ∈ projectedHit V K G ∧
    segment V (projectedHit V K G) Q = I := by
  dsimp only at l
  rw [pull_filter c h] at l
  let J := raisedFilter V A R L a I (d.world g)
        (localValue (checkInclusion d.site (d.before g)) ((d.before g).name τ) f) (d.active g W)
  have e : J = projectedHit V K G := by
    ext q
    by_cases m : V.mem q A
    · rw [← k.cut G]
      exact r g I v W _ m
    exact ⟨fun i => (m (l.1.inside _ i).1).elim,
      fun ⟨_,_,t⟩ => (m (k.pair t).1).elim⟩
  rw [← e]
  exact ⟨l.1,l.2.2.1,l.2.1.trans (trace_filter h)⟩

end IU13B2.Dyadic.InternalTree.Loom
