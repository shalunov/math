import WeftJointGraph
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

/-- A node is its ordinal together with the set it denotes. Any witness
for the local NOR equation will do, even if two derivations share a node. -/
def sourceHit (V : ZFCModel.{0}) (Y x : V.obj) :=
  ∃ b B, V.atPair Y b B ∧ V.mem x B

def fires (V : ZFCModel.{0}) (u x : V.obj) := ∃ n, V.mem n x ∧ V.mem n u

def equation (V : ZFCModel.{0}) (C₀ Y u B : V.obj) :=
  ∀ x, V.mem x C₀ → (V.mem x B ↔ ¬ fires V u x ∧ ¬ sourceHit V Y x)

def makes (V : ZFCModel.{0}) (C₀ A α B : V.obj) :=
  ∃ Y u, V.sub Y A ∧ V.mem u C₀ ∧
    (∀ b D, V.atPair Y b D → V.mem b α) ∧ equation V C₀ Y u B

def stableNodes (V : ZFCModel.{0}) (C₀ A : V.obj) :=
  ∀ α B, V.atPair A α B → makes V C₀ A α B

def admissibleNodes (V : ZFCModel.{0}) (C₀ N Ω A : V.obj) :=
  V.sub A N ∧ V.AtMost A Ω ∧ stableNodes V C₀ A

def represents (V : ZFCModel.{0}) (C₀ N Ω B A : V.obj) :=
  admissibleNodes V C₀ N Ω A ∧ ∃ α, V.atPair A α B

theorem dRep (V : ZFCModel.{0}) (c n o b a : Nat) :
    V.D (fun s => represents V (s c) (s n) (s o) (s b) (s a)) := by
  unfold represents admissibleNodes stableNodes makes equation sourceHit fires
  sets16410

def classes (V : ZFCModel.{0}) (N S : V.obj) :=
  ∀ B, V.mem B S ↔ V.sub B (C V) ∧ ∃ A, represents V (C V) N V.omega B A

theorem class_exists (V : ZFCModel.{0}) (N : V.obj) : ∃ S, classes V N S := by
  obtain ⟨S,h⟩ := V.cut (V.power (C V)) (push (C V) (push N (V.env V.omega)))
    (fun s => ∃ A, represents V (s 1) (s 2) (s 3) (s 0) A)
    (by apply D.some; apply dRep)
  exact ⟨S,fun _ => (h _).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)⟩

end IU13B2.Dyadic.InternalTree.Loom
