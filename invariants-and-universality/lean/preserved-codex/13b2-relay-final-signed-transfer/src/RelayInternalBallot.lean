import RelayInternalGeneric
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

abbrev Bid (V : ZFCModel.{0}) := V.obj → (Nat → V.obj) → V.obj → Prop

def askCut (V : ZFCModel.{0}) (J : Bid V) (A : V.obj) :=
  ∀ P L (s : Nat → V.obj), V.mem P A → V.mem L A → (∀ i, V.mem (s i) A) →
    ∃ D, V.mem D A ∧ ∀ p, V.mem p D ↔ V.mem p P ∧ J L s p

theorem ask_cut (J : Bid V) (d : ∀ a b (r : Nat → Nat),
    V.D (fun s => J (s a) (fun i => s (r i)) (s b))) : Needs V (askCut V J) := by
  have c : V.D (fun s => ∀ p, V.mem p (s 0) ↔ V.mem p (s 1) ∧
      J (s 2) (fun i => s (i+3)) p) := by
    apply D.every
    exact (D.atom V 0 1).iff ((D.atom V 0 2).both (d 3 0 (fun i => i+4)))
  apply (selection _ c).gives
  intro A h P L s m n t
  apply h (push P (push L s))
  · rintro (_|_|i)
    · exact m
    · exact n
    exact t i
  obtain ⟨_,l⟩ := V.cut P (push L s)
    (fun s => J (s 1) (fun i => s (i+2)) (s 0)) (d 1 0 (fun i => i+2))
  exact ⟨_,l⟩

def blocksAll (V : ZFCModel.{0}) (φ : Formula) (L : V.obj) (s : Nat → V.obj) (p : V.obj) :=
  ∀ q, V.atPair L q p → ¬ Interpret V L s φ q

def choosable (V : ZFCModel.{0}) (φ : Formula) (L : V.obj) (s : Nat → V.obj) (p : V.obj) :=
  Interpret V L s φ p ∨ blocksAll V φ L s p

def testsAll (V : ZFCModel.{0}) (φ : Formula) (L : V.obj) (s : Nat → V.obj) (p : V.obj) :=
  Interpret V L s (.all φ) p ∨ ∃ x, blocksAll V φ L (push x s) p

theorem dBlocks (V : ZFCModel.{0}) (φ : Formula) (a b : Nat) (r : Nat → Nat) :
    V.D (fun s => blocksAll V φ (s a) (fun i => s (r i)) (s b)) := by
  unfold blocksAll
  apply D.every
  exact (D.atPair V (a+1) 0 (b+1)).imp (dInterpret V φ (a+1) 0 (fun i => r i+1)).neg

theorem ask_decide (V : ZFCModel.{0}) (φ : Formula) :
    Needs V (askCut V (choosable V φ)) := by
  apply ask_cut
  intro a b r
  exact (dInterpret V φ a b r).either (dBlocks V φ a b r)

end IU13B2.Dyadic.InternalTree.Loom
