import RiseGroundSyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Construction

def Seed (V : ZFCModel.{0}) (o P A : V.obj) :=
  ∃ B K, (∀ t, V.mem t B ↔ Rounded V o t) ∧
    (∀ X, V.mem X K ↔ V.sub X B ∧ ∃ n, V.mem n o ∧ V.Equinum X n) ∧
    ∀ x, V.mem x K → ∃ w, V.mem w A ∧ Checked V P x w

theorem seedF (o P A : Nat) : Uniform (fun M s => Seed M (s o) (s P) (s A)) := by
  unfold Seed Rounded
  repeat first | apply tagF | apply checkedF | apply equiF | apply memF | apply subF
               | apply con | apply SyntaxAll.cond | apply toF | apply allF | apply exF

def Body (V : ZFCModel.{0}) (Ω o p : V.obj) :=
  (∀ t, V.mem t p → ∃ x v, t = V.ordered x v) ∧
  (∀ x v w, V.atPair p x v → V.atPair p x w → v = w) ∧
  ∃ A, V.sub A Ω ∧ V.AtMost A o ∧ ∀ x, support V p x → V.mem x A

theorem bodyF (Ω o p : Nat) : Uniform (fun M s => Body M (s Ω) (s o) (s p)) := by
  unfold Body support
  repeat first | apply cardF | apply memF | apply entryF | apply subF | apply pairF | apply eqF
               | apply con | apply toF | apply allF | apply exF

theorem lineF (T p a v : Nat) :
    Uniform (fun M s => M.atPair (s T) (s p) (M.ordered (s a) (s v))) :=
  binaryF _ _ _ _

theorem linkF (D p a v w : Nat) : Uniform (fun M s =>
    M.atPair (s D) (s p) (M.ordered (s a) (M.ordered (s v) (s w)))) := by
  apply SyntaxAll.change (P₀ := fun M s =>
    ∃ z, z = M.ordered (s v) (s w) ∧ M.atPair (s D) (s p) (M.ordered (s a) z))
  · apply exF; apply con; apply pairF; apply lineF
  exact fun _ _ => ⟨by rintro ⟨_,rfl,h⟩; exact h,fun h => ⟨_,rfl,h⟩⟩

theorem belowF (D p q : Nat) :
    Uniform (fun M s => below M (s D) (s p) (s q)) := by
  unfold below extendsAt
  repeat first | apply linkF | apply preF | apply entryF | apply eqF | apply dis | apply toF
               | apply con | apply exF | apply allF

def Schematic (V : ZFCModel.{0}) (Ω o P L T D : V.obj) :=
  (∀ p, V.mem p P ↔ Body V Ω o p ∧ ∀ x v, V.atPair p x v → allows V T p x v) ∧
  (∀ p q, V.mem p P → V.mem q P → (V.atPair L p q ↔ below V D p q)) ∧
  (∀ p q r, V.mem p P → V.mem q P → V.mem r P →
    V.atPair L p q → V.atPair L q r → V.atPair L p r) ∧
  ∀ x v r s, V.mem x Ω → V.mem r P → V.mem s P →
    early V r x → early V s x → V.atPair L s r →
    V.atPair T r (V.ordered x v) → V.atPair T s (V.ordered x v)

theorem schematicF (Ω o P L T D : Nat) :
    Uniform (fun M s => Schematic M (s Ω) (s o) (s P) (s L) (s T) (s D)) := by
  unfold Schematic allows early support
  repeat first | apply lineF | apply bodyF | apply belowF | apply preF | apply memF | apply pairF
               | apply entryF | apply SyntaxAll.cond | apply con | apply toF | apply exF | apply allF

end IU13B2.Dyadic.InternalTree.Rise
