import WeftOldEvaluator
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

theorem old_trace_point (e : Inclusion V E) (o : e.j V.omegaOne = E.omegaOne)
    {v Z : E.obj} (h : OldTrace e A v Z) :
    ∃ X Y K U F i π z, Circuit V X Y U F ∧ V.mem i X ∧ Grid V π ∧
      jointPoint V A X Y K π i e v z ∧
      ∀ x, E.mem x (C E) → (E.mem x Z ↔ pairedTest E (e.j X) (e.j Y) (e.j K) (e.j π) (e.j i) x z) := by
  obtain ⟨W⟩ := stock_exists V
  obtain ⟨π,_,d,_⟩ := book_exists W
  obtain ⟨X,Y,K,U,F,i,z,a,b,q,l⟩ := old_evaluator e o d h.1
  refine ⟨X,Y,K,U,F,i,π,z,a,b,d,⟨q,?_⟩,l⟩
  intro x m
  obtain ⟨y,_,w,t⟩ := h.2 _ m
  rw [←w,e.graph]
  exact t.symm.trans (l _ (old_real e m))

theorem paired_tests (c : Circuit V X Y U F) (m : V.mem i X) (d : Grid V π)
    (j : compiled V X Y K π i f) {M : Presentation O} {t : GraphReader V}
    (h : TwoTests M A f B t) : JointTests M A B t X Y K π i := by
  refine ⟨h.1,?_⟩
  intro x y l₀ i₀ n₀
  obtain ⟨h₂,h₃⟩ := h.2 x y l₀ i₀ n₀
  exact ⟨h₂.trans (paired_possible c m d (j x l₀) _ _ _ _),
    h₃.trans (paired_possible c m d (j x l₀) _ _ _ _)⟩

end IU13B2.Dyadic.InternalTree.Loom
