import ShuttleOutside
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

theorem common_candidate [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (W : Stock V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (τ : V.obj)
    (c₀ : Count V S) (forms : List Formula) (params : List V.obj) :
    ∃ α χ H A U f N b π d r v X Y Z, Universe V α χ H ∧
      Setup M H A U f S b π τ d r v X Y Z (ownDense :: ownChild :: ownApp :: ownLive :: forms) ∧
      (∀ x ∈ params, V.mem x A) ∧ V.mem N A ∧ V.mem V.omegaTwo A ∧
      Rise.Ready V P L A ∧ candidateOrders V P L T D₀ A U f ∧
      (¬ V.mem (V.app f V.omegaTwo) A) ∧ slotLaw V A f Q₀ R₀ ∧
      ∃ Q, ∃ cut : Cut V P (V.app f V.omegaTwo) Q, (¬ V.sub Q (V.app f P)) ∧
        primaryMasters V P L A U f Q₀ R₀ Q (cut_order sys.iter.orderOn cut) ∧
      ∃ k Γ₀ Γ ζ, ∀ p, V.mem p P → V.mem p A →
        ∃ q n, Serves M A b π τ d r v X Y p q ∧ V.mem n V.omega ∧ V.app b n = p ∧
          Reconstruct sys M ζ k Γ₀ Γ A b π τ d r v X Y n p q ∧
          ∀ {G}, ∀ g : Generic (internalOrder sys.iter.orderOn) G, q ∈ G →
            localEvaluation M A U f p τ N g := by
  obtain ⟨xs,r₀⟩ := primary_params sys s m W
  obtain ⟨α,χ,H,A,U,f,N,b,π,d,r,v,X,Y,Z,h,g,e,j,i,y,o,Q,l,u⟩ :=
    own_candidate sys M τ c₀ (ownApp :: ownLive :: forms) (xs ++ params)
  obtain ⟨z,w⟩ := r₀ g.collapse h.transitive (by simp) (by simp) (by simp)
    (fun x a => e x (List.mem_append_left _ a)) y i l
  exact ⟨α,χ,H,A,U,f,N,b,π,d,r,v,X,Y,Z,h,g,fun x a => e x (List.mem_append_right _ a),j,i,y,o,
    height_out g.collapse i,z,Q,l,cut_out sys g.collapse i l y.2.1,w,u⟩

end IU13B2.Dyadic.InternalTree.Loom
