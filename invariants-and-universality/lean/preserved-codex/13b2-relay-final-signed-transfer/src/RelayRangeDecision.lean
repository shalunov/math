import RelayRangeArguments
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

def testsDigits (V : ZFCModel.{0}) (π r D P L q i : V.obj)
    (u : Fin 24 → V.obj) (φ : Formula) :=
  ∀ s, V.mem s (C V) → ∀ T, V.mem T (C V) → ∀ P', V.mem P' (C V) →
    ∀ L', V.mem L' (C V) → ∀ B, V.mem B (C V) → ∀ c, V.mem c (C V) →
    ∀ f, V.mem f (C V) → ∀ q', V.mem q' (C V) → ∀ i', V.mem i' (C V) →
    ∀ v : Fin 24 → V.obj, (∀ j, V.mem (v j) (C V)) →
    nextDiagram V π r D s T P' L' B c f →
    linkedIndices V π D T f P P' → linkedIndices V π D T f L L' →
    linkedIndices V π D T f q q' → linkedIndices V π D T f i i' →
    (∀ j, linkedIndices V π D T f (u j) (v j)) →
    Bit V π s q' B → diagramSat V π s V.omega (push B (push i' (readWindow v))) φ

theorem testsDigits_iff (V : ZFCModel.{0}) (π r D P L q i : V.obj)
    (u : Fin 24 → V.obj) (φ : Formula) :
    testsDigits V π r D P L q i u φ ↔ digitDecision V π r D P L q i u φ := by
  constructor
  · intro h s T P' L' B c f q' i' v n p l a b w
    have z := n.column.1
    exact h _ n.real _ z _ (below_real z n.carrier) _ (below_real z n.order)
      _ (digit_is_real n.filter) _ n.values.code _ n.link.real _ (below_real z a.2.1)
      _ (below_real z b.2.1) v (fun j => below_real z (w j).2.1) n p l a b w
  intro h s _ T _ P' _ L' _ B _ c _ f _ q' _ i' _ v _
  exact h s T P' L' B c f q' i' v

theorem readPush {α β : Type} (s : α → β) (x y : α) (κ : Fin 24 → α) :
    s ∘ push x (push y (readWindow κ)) = push (s x) (push (s y) (readWindow (s ∘ κ))) := by
  rw [window_map]
  funext i
  rcases i with _|(_|i) <;> rfl

theorem liftable.readPushTest (r x y : Nat) (κ : Fin 24 → Nat) (θ : Formula) :
    liftable (fun V _ π s => diagramSat V π (s r) V.omega
      (push (s x) (push (s y) (readWindow (s ∘ κ)))) θ) := by
  apply (liftable.digits r (push x (push y (readWindow κ))) θ).congr
  intro V A d s
  rw [readPush]

theorem liftable.decision (r D P L q i : Nat) (u : Fin 24 → Nat) (θ : Formula) :
    liftable (fun V _ π s => digitDecision V π (s r) (s D) (s P) (s L) (s q) (s i)
      (s ∘ u) θ) := by
  simp only [←testsDigits_iff,testsDigits]
  iterate 9 apply liftable.allReal
  apply liftable.allBlock
  intro ρ κ
  apply liftable.imp
  · exact liftable.nextTest (ρ (r+9)) (ρ (D+9)) (ρ 8) (ρ 7) (ρ 6) (ρ 5) (ρ 4) (ρ 3) (ρ 2)
  apply liftable.imp
  · exact liftable.linked (ρ (D+9)) (ρ 7) (ρ 2) (ρ (P+9)) (ρ 6)
  apply liftable.imp
  · exact liftable.linked (ρ (D+9)) (ρ 7) (ρ 2) (ρ (L+9)) (ρ 5)
  apply liftable.imp
  · exact liftable.linked (ρ (D+9)) (ρ 7) (ρ 2) (ρ (q+9)) (ρ 1)
  apply liftable.imp
  · exact liftable.linked (ρ (D+9)) (ρ 7) (ρ 2) (ρ (i+9)) (ρ 0)
  apply liftable.imp
  · apply liftable.allFin
    exact fun j => liftable.linked (ρ (D+9)) (ρ 7) (ρ 2) (ρ (u j+9)) (κ j)
  exact (liftable.bit (ρ 8) (ρ 1) (ρ 4)).imp (liftable.readPushTest (ρ 8) (ρ 4) (ρ 0) κ θ)

end IU13B2.Dyadic.InternalTree.Loom
