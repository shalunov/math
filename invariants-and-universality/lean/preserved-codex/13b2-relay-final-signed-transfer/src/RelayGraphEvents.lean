import RelayNecessity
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

theorem event_dense (V : ZFCModel.{0}) (R L D : Nat) :
    eventCode V (fun _ s => DenseOn V (s R) (s L) (s D)) := by
  apply event_static
  intro ι
  change V.D (fun s => DenseOn V (s (ι R)) (s (ι L)) (s (ι D)))
  unfold DenseOn
  int16410

theorem event_prefix (V : ZFCModel.{0}) (p b u : Nat) :
    eventCode V (fun _ s => Bank13B2.Prefix V (s p) (s b) (s u)) := by
  apply event_static
  intro ι
  change V.D (fun s => Bank13B2.Prefix V (s (ι p)) (s (ι b)) (s (ι u)))
  unfold Bank13B2.Prefix
  int16410

theorem event_filter (V : ZFCModel.{0}) (R L A N : Nat) :
    eventCode V (fun G s => LocalFilter V (s R) (s L) (s A) (projectedHit V (s N) G)) := by
  apply event_change (α₀ := fun G s =>
    (∀ p ∈ projectedHit V (s N) G, V.mem p (s A) ∧ V.mem p (s R)) ∧
    (∃ p, p ∈ projectedHit V (s N) G) ∧
    (∀ p ∈ projectedHit V (s N) G, ∀ q, V.mem q (s A) → V.mem q (s R) →
      V.atPair (s L) p q → q ∈ projectedHit V (s N) G) ∧
    (∀ p ∈ projectedHit V (s N) G, ∀ q ∈ projectedHit V (s N) G,
      ∃ z ∈ projectedHit V (s N) G, V.atPair (s L) z p ∧ V.atPair (s L) z q) ∧
    (∀ D, V.mem D (s A) → DenseOn V (s R) (s L) D →
      ∃ p ∈ projectedHit V (s N) G, V.mem p (s A) ∧ V.mem p D))
  · repeat first | apply event_signal | apply event_dense | apply event_mem | apply event_entry | apply event_and | apply event_all | apply event_imp | apply event_ex
  intro G s
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,
    fun h => ⟨h.inside,h.inhabited,h.weak,h.directed,h.meets⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
