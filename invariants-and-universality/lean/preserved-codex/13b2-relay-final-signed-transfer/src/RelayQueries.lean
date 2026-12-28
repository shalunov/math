import RelaySyntax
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

def locallyMiss (V : ZFCModel.{0}) (φ : Formula) (H L t p : V.obj) :=
  ∀ q, V.atPair L q p → ¬ localForce V H L t φ q

def localCounter (V : ZFCModel.{0}) (φ : Formula) (H L t p x : V.obj) :=
  ∃ u, u = V.ordered x t ∧ locallyMiss V φ H L u p

def posOrNeg (V : ZFCModel.{0}) (φ : Formula) (H L t p : V.obj) :=
  localForce V H L t φ p ∨ locallyMiss V φ H L t p

def allOrCounter (V : ZFCModel.{0}) (φ : Formula) (H L t p : V.obj) :=
  localForce V H L t (.all φ) p ∨ ∃ x, V.mem x H ∧ localCounter V φ H L t p x

theorem dLocallyMiss (V : ZFCModel.{0}) (φ : Formula) (H L t p : Nat) :
    V.D (fun s => locallyMiss V φ (s H) (s L) (s t) (s p)) := by
  unfold locallyMiss
  apply D.every; apply D.imp; apply D.atPair; apply D.neg; apply dLocalForce

theorem dLocalCounter (V : ZFCModel.{0}) (φ : Formula) (H L t p x : Nat) :
    V.D (fun s => localCounter V φ (s H) (s L) (s t) (s p) (s x)) := by
  unfold localCounter
  apply D.some; apply D.both; apply D.orderedEq; apply dLocallyMiss

theorem dPosOrNeg (V : ZFCModel.{0}) (φ : Formula) (H L t p : Nat) :
    V.D (fun s => posOrNeg V φ (s H) (s L) (s t) (s p)) := by
  unfold posOrNeg
  apply D.either; apply dLocalForce; apply dLocallyMiss

theorem dAllOrCounter (V : ZFCModel.{0}) (φ : Formula) (H L t p : Nat) :
    V.D (fun s => allOrCounter V φ (s H) (s L) (s t) (s p)) := by
  unfold allOrCounter
  apply D.either; apply dLocalForce; apply D.some; apply D.both; apply D.atom; apply dLocalCounter

theorem local_decide (M : Presentation O) (φ : Formula) (H t : V.obj) (v : O.valid p) :
    ∃ q, Refines O q p ∧ posOrNeg V φ H M.edges t q := by
  by_cases b : ∃ q, Refines O q p ∧ localForce V H M.edges t φ q
  · obtain ⟨_,j,w⟩ := b
    exact ⟨_,j,.inl w⟩
  exact ⟨_,self v,.inr fun _ i w => b ⟨_,(M.edge _ _).mp i,w⟩⟩

theorem local_all_decide (M : Presentation O) (φ : Formula) (H t : V.obj) (v : O.valid p) :
    ∃ q, Refines O q p ∧ allOrCounter V φ H M.edges t q := by
  by_cases b : localForce V H M.edges t (.all φ) p
  · exact ⟨_,self v,.inl b⟩
  simp only [localForce] at b
  push Not at b
  obtain ⟨x,i,q,d,w⟩ := b
  exact ⟨_,(M.edge _ _).mp d,.inr ⟨x,i,_,rfl,w⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
