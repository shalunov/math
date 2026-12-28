import WeftBorelTests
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

def sided (V : ZFCModel.{0}) (C₀ F A f : V.obj) (β : Prop) (u : V.obj) :=
  ∃ x y, V.mem x C₀ ∧ V.mem y C₀ ∧ V.atPair F x y ∧ V.atPair f x u ∧ (V.atPair A x y ↔ β)

def side (V : ZFCModel.{0}) (C₀ F A f D : V.obj) (β : Prop) (B : V.obj) :=
  ∀ u, V.mem u B ↔ V.mem u D ∧ sided V C₀ F A f β u

theorem take_side (V : ZFCModel.{0}) (C₀ F A f D : V.obj) (β : Prop) :
    ∃ B, side V C₀ F A f D β B := by
  obtain ⟨B,w⟩ := V.cut D (push C₀ (push F (push A (V.env f))))
    (fun s => sided V (s 1) (s 2) (s 3) (s 4) β (s 0)) (by
      unfold sided
      by_cases b : β
      · simp only [iff_true_intro b,iff_true]
        int16410
      simp only [iff_false_intro b,iff_false]
      int16410)
  exact ⟨B,w⟩

theorem side_constraints (w : constraints V D) (s : side V C₀ F A f D β B) :
    constraints V B := fun _ i => w _ ((s _).mp i).1

theorem signed_borel (w : constraints V D) (u : V.mem x D) (β : Prop) :
    Event V (fun t => testPoint V x t ↔ β) := by
  have l := test_event w u
  by_cases p : β
  · exact l.agree fun _ _ => (iff_of_eq (iff_true _)).symm.trans (iff_congr Iff.rfl (iff_true_intro p).symm)
  exact l.neg.agree fun _ _ => (iff_of_eq (iff_false _)).symm.trans (iff_congr Iff.rfl (iff_false_intro p).symm)

end IU13B2.Dyadic.InternalTree.Loom
