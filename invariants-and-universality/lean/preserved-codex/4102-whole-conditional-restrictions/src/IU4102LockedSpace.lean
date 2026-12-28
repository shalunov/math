import IU4102TwoTriangleTails
import IU4102MatchJoint
import IU4102JointCylinderService
import IU4102LockedBanks
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o N X p u v e k i j l c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁
  h U₀ U D₀ D₂ P Q D A B Z n b d x s t y g M F V₂ V₃ c₂ p₁ p₃ q₃ q₁ z₀ : V}
variable {priv₀ local₀ local₂ : Prop}

/-- The typed-test parameter s and a complete transported middle y
use separate tapes. They must agree below the middle cut. -/
def LockedSpace (w a L W N u v p V₀ V₁ j l D₀ D₂ U₀ Q P : V) : Prop :=
  ∀ x, x ∈ P ↔ maps x w w ∧ ∃ s t y b A B Z U,
    val u x s ∧ val v x t ∧ val u t y ∧ val v t b ∧
    val V₀ s A ∧ val V₁ s B ∧ val p y Z ∧
    RawBelow D₀ A l ∧ RawBelow Z B j ∧ ActionPair w N u v U b ∧
    MovedDiagram w a L W U D₂ Z ∧ val Q U₀ U
set_option maxHeartbeats 1400000 in
theorem lockedSpace (H : ZF V) (w a L W N u v p V₀ V₁ j l D₀ D₂ U₀ Q : V) :
    ∃ P, LockedSpace w a L W N u v p V₀ V₁ j l D₀ D₂ U₀ Q P := by
  obtain ⟨S,gs⟩ := graphSpace H w w
  obtain ⟨P,rule⟩ := sep H S (fun x => ∃ s t y b A B Z U,
    val u x s ∧ val v x t ∧ val u t y ∧ val v t b ∧
    val V₀ s A ∧ val V₁ s B ∧ val p y Z ∧
    RawBelow D₀ A l ∧ RawBelow Z B j ∧ ActionPair w N u v U b ∧
    MovedDiagram w a L W U D₂ Z ∧ val Q U₀ U)
    (ex (ex (ex (ex (ex (ex (ex (ex (both (valF 14 8 7) (both (valF 15 8 6) (both (valF 14 6 5) (both (valF 15 6 4) (both (valF 17 7 3) (both (valF 18 7 2) (both (valF 16 5 1) (both (rawBelowF 21 3 20) (both (rawBelowF 1 2 19) (both (actionPairF 9 13 14 15 0 4) (both (movedDiagramF 9 10 11 12 0 22 1) (valF 24 23 0))))))))))))))))))))
    (push w (push a (push L (push W (push N (push u (push v (push p (push V₀ (push V₁ (push j (push l (push D₀ (push D₂ (push U₀ (fun _ => Q))))))))))))))))
    (by intro; simp only [exS,andS,valS,rawBelowS,actionPairS,movedDiagramS,push])
  exact ⟨P,fun x => (rule x).trans (and_congr (gs x) Iff.rfl)⟩

#print axioms lockedSpace
end IU4102.Native
