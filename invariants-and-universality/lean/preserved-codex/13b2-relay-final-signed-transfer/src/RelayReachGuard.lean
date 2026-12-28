import RelayReachBlocks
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

theorem liftable.allBlock {n : Nat}
    {W : (K : ZFCModel.{0}) → K.obj → K.obj → (Nat → K.obj) → (Fin n → K.obj) → Prop}
    (h : ∀ (ρ : Nat → Nat) (κ : Fin n → Nat),
      liftable (fun K A d s => W K A d (s ∘ ρ) (s ∘ κ))) :
    liftable (fun K A d s => ∀ v : Fin n → K.obj, (∀ i, K.mem (v i) (C K)) → W K A d s v) := by
  apply (liftable.existsBlock (W := fun K A d s v => ¬ W K A d s v)
    (fun ρ κ => (h ρ κ).neg)).neg.congr
  intro V A d s
  simp only [not_exists,not_and,not_not]

theorem liftable.allowed
    {W : (K : ZFCModel.{0}) → K.obj → K.obj → (Nat → K.obj) → K.obj → Prop}
    (b : ∀ K A d s x, W K A d s x → K.mem x (C K))
    (u : liftable (fun K A d s => W K A d (fun i => s (i+1)) (s 0))) :
    liftable (fun K A d s => ∃ x, W K A d s x) := by
  apply (liftable.existsReal (W := W) u).congr
  intro K A d s
  exact ⟨fun ⟨x,_,k⟩ => ⟨x,k⟩,fun ⟨x,k⟩ => ⟨x,b _ _ _ _ _ k,k⟩⟩

theorem liftable.exception
    {W : (K : ZFCModel.{0}) → K.obj → K.obj → (Nat → K.obj) → K.obj → Prop}
    (b : ∀ K A d s x, ¬ W K A d s x → K.mem x (C K))
    (u : liftable (fun K A d s => W K A d (fun i => s (i+1)) (s 0))) :
    liftable (fun K A d s => ∀ x, W K A d s x) := by
  apply (liftable.allowed (W := fun K A d s x => ¬ W K A d s x) b u.neg).neg.congr
  exact fun _ _ _ _ => not_exists_not

theorem liftable.tupleAllowed {n : Nat}
    {W : (K : ZFCModel.{0}) → K.obj → K.obj → (Nat → K.obj) → (Fin n → K.obj) → Prop}
    (b : ∀ K A d s v, W K A d s v → ∀ i, K.mem (v i) (C K))
    (h : ∀ (ρ : Nat → Nat) (κ : Fin n → Nat),
      liftable (fun K A d s => W K A d (s ∘ ρ) (s ∘ κ))) :
    liftable (fun K A d s => ∃ v, W K A d s v) := by
  apply (liftable.existsBlock (W := W) h).congr
  intro K A d s
  exact ⟨fun ⟨x,_,k⟩ => ⟨x,k⟩,fun ⟨x,k⟩ => ⟨x,b _ _ _ _ _ k,k⟩⟩

theorem liftable.tupleException {n : Nat}
    {W : (K : ZFCModel.{0}) → K.obj → K.obj → (Nat → K.obj) → (Fin n → K.obj) → Prop}
    (b : ∀ K A d s v, ¬ W K A d s v → ∀ i, K.mem (v i) (C K))
    (h : ∀ (ρ : Nat → Nat) (κ : Fin n → Nat),
      liftable (fun K A d s => W K A d (s ∘ ρ) (s ∘ κ))) :
    liftable (fun K A d s => ∀ v, W K A d s v) := by
  apply (liftable.tupleAllowed (W := fun K A d s x => ¬ W K A d s x) b
    (fun ρ κ => (h ρ κ).neg)).neg.congr
  exact fun _ _ _ _ => not_exists_not

end IU13B2.Dyadic.InternalTree.Loom
