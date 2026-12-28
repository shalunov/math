import RelaySceneBit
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

theorem ball_pair (V : ZFCModel.{0}) (X Y : V.obj) (W : V.obj → V.obj → Prop) :
    (∀ i j, V.mem i X → V.mem j Y → W i j) ↔
    (∀ i, V.mem i X → ∀ j, V.mem j Y → W i j) :=
  ⟨fun p i m j n => p i j m n,fun p i j m n => p i m j n⟩

theorem ball_three (V : ZFCModel.{0}) (X Y Z : V.obj) (W : V.obj → V.obj → V.obj → Prop) :
    (∀ i j k, V.mem i X → V.mem j Y → V.mem k Z → W i j k) ↔
    (∀ i, V.mem i X → ∀ j, V.mem j Y → ∀ k, V.mem k Z → W i j k) :=
  ⟨fun p i m j n k o => p i j k m n o,fun p i j k m n o => p i m j n k o⟩

theorem ball_four (V : ZFCModel.{0}) (X Y Z W : V.obj) (P : V.obj → V.obj → V.obj → V.obj → Prop) :
    (∀ i j k l, V.mem i X → V.mem j Y → V.mem k Z → V.mem l W → P i j k l) ↔
    (∀ i, V.mem i X → ∀ j, V.mem j Y → ∀ k, V.mem k Z → ∀ l, V.mem l W → P i j k l) :=
  ⟨fun p i m j n k o l q => p i j k l m n o q,fun p i j k l m n o q => p i m j n k o l q⟩

theorem bex_pair (V : ZFCModel.{0}) (X Y : V.obj) (W : V.obj → V.obj → Prop) :
    (∃ i j, V.mem i X ∧ V.mem j Y ∧ W i j) ↔
    (∃ i, V.mem i X ∧ ∃ j, V.mem j Y ∧ W i j) := by
  exact ⟨fun ⟨i,j,m,n,t⟩ => ⟨i,m,j,n,t⟩,fun ⟨i,m,j,n,t⟩ => ⟨i,j,m,n,t⟩⟩

theorem bex_three (V : ZFCModel.{0}) (X Y Z : V.obj) (W : V.obj → V.obj → V.obj → Prop) :
    (∃ i j k, V.mem i X ∧ V.mem j Y ∧ V.mem k Z ∧ W i j k) ↔
    (∃ i, V.mem i X ∧ ∃ j, V.mem j Y ∧ ∃ k, V.mem k Z ∧ W i j k) :=
  ⟨fun ⟨i,j,k,m,n,o,t⟩ => ⟨i,m,j,n,k,o,t⟩,fun ⟨i,m,j,n,k,o,t⟩ => ⟨i,j,k,m,n,o,t⟩⟩

theorem bex_four (V : ZFCModel.{0}) (X Y Z W : V.obj) (P : V.obj → V.obj → V.obj → V.obj → Prop) :
    (∃ i j k l, V.mem i X ∧ V.mem j Y ∧ V.mem k Z ∧ V.mem l W ∧ P i j k l) ↔
    (∃ i, V.mem i X ∧ ∃ j, V.mem j Y ∧ ∃ k, V.mem k Z ∧ ∃ l, V.mem l W ∧ P i j k l) :=
  ⟨fun ⟨i,j,k,l,m,n,o,q,t⟩ => ⟨i,m,j,n,k,o,l,q,t⟩,
    fun ⟨i,m,j,n,k,o,l,q,t⟩ => ⟨i,j,k,l,m,n,o,q,t⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
