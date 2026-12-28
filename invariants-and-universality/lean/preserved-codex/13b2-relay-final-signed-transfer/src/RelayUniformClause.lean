import RelayUniformGround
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

open IU11121.Hull

def linkedIndices (V : ZFCModel.{0}) (π D T f i j : V.obj) :=
  V.mem i D ∧ V.mem j T ∧ Bit V π f i j

def digitDecision (V : ZFCModel.{0}) (π r D P L q i : V.obj)
    (u : Fin 24 → V.obj) (φ : Formula) :=
  ∀ s T P' L' B c f q' i', ∀ v : Fin 24 → V.obj,
    nextDiagram V π r D s T P' L' B c f →
    linkedIndices V π D T f P P' → linkedIndices V π D T f L L' →
    linkedIndices V π D T f q q' → linkedIndices V π D T f i i' →
    (∀ j, linkedIndices V π D T f (u j) (v j)) →
    Bit V π s q' B → diagramSat V π s V.omega (push B (push i' (readWindow v))) φ

def everyReading (V : ZFCModel.{0}) (U P L q i : V.obj) (u : Fin 24 → V.obj) (φ : Formula) :=
  ∀ X B, Count V X → forcingPair V U X P L B → V.mem q B →
    Sat V X (push B (push i (readWindow u))) φ

theorem fixedDecision.readings {u : Fin 24 → V.obj}
    (a : fixedDecision V U P L q (readWindow u) φ) : everyReading V U P L q V.omega u φ :=
  fun _ _ _ c i => a.all c i

theorem Diagram.accept {u : Fin 24 → V.obj} (b : Diagram V π Y d r)
    (n : V.mem B V.omega) (o : V.mem i V.omega) (t : ∀ j, V.mem (u j) V.omega) :
    diagramSat V π r V.omega (push B (push i (readWindow u))) φ ↔
      Sat V Y (push (V.app d B) (push (V.app d i) (readWindow (V.app d ∘ u)))) φ := by
  rw [b.sat b.all φ _ (slot_indices n o (window_valid (J := fun x => V.mem x V.omega) t))]
  rw [compose_pair,window_map]

end IU13B2.Dyadic.InternalTree.Loom
