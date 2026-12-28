import ShuttlePushOut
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

theorem signed_projection [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀)
    (v₀ : vertical V B) (a₀ : Circuit V X Y Z F) (u₀ : V.mem i X) (d₀ : Grid V π)
    (c₀ : compiled V X Y K π i k) (w : constraints V D) (b₀ : V.Map k (C V) D)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g₀ : Generic (internalOrder sys.iter.orderOn) G)
    {t : (extension M g₀).obj} (ht : GraphTrace V Q₀ R₀ B k G (checkInclusion M g₀) t) :
    readerConclusion sys B Q₀ R₀ ∨
    ∃ τ p, g₀.name τ = t ∧ p ∈ G ∧ TraceCondition M Q₀ R₀ B k τ p ∧
    (∀ J Q q, V.mem J V.omegaOne → V.mem V.empty J → ∀ c : Cut V P J Q,
      Bank13B2.Prefix V p J q → ∀ A, Count V A →
      ∃ σ, ReadsSubset V (Cross.graph (cut_order sys.iter.orderOn c)) Q₀ R₀ B k q A σ) ∧
    ∀ S, Count V S → ∀ params : List V.obj,
    ∃ H A U f N q q₀ Q, Collapse V H A U f [ownDense,ownChild,ownApp,ownLive] ∧
      (∀ x ∈ params, V.mem x A) ∧ candidateOrders V P L T D₀ A U f ∧
      V.mem V.omegaTwo A ∧ ¬ V.mem (V.app f V.omegaTwo) A ∧
      ∃ cut : Cut V P (V.app f V.omegaTwo) Q, ¬ V.sub Q (V.app f P) ∧
      Bank13B2.Prefix V q (V.app f V.omegaTwo) q₀ ∧ Reading.Master V Q L A q₀ ∧
      let M' := Cross.graph (cut_order sys.iter.orderOn cut)
      comparisonFailure V Q₀ R₀ A U f B k τ N p q q₀ Q L M M' ∧
      PushesOutside sys cut M' A f Q₀ R₀ B k q₀ := by
  rcases same_stage_alternative sys s m v₀ a₀ u₀ d₀ c₀ w b₀ M g₀ ht with h|⟨τ,p,j,l,r,y⟩
  · exact .inl h
  right
  refine ⟨τ,p,j,l,r,?_,?_⟩
  · intro J Q q o e c h _ u
    exact project_countable sys s a₀ u₀ c₀ b₀ M r o e c _ h u
  intro S u params
  obtain ⟨_,_,H,A,U,f,N,_,_,_,_,_,_,_,_,_,t₁,_,_,_,d,_,i₁,_,e₁,i₂,_,Q,c,n,q,q₀,
    _,_,_,_,_,_,_,_,_,r',a,z⟩ := y S u params
  obtain ⟨l₀,o,_⟩ := own_height t₁.collapse i₁
  exact ⟨H,A,U,f,N,q,q₀,Q,t₁.collapse,d,e₁,i₁,i₂,c,n,r',a,z,
    push_out sys s a₀ u₀ c₀ b₀ M l₀ o c _ a t₁.collapse.hull.count z⟩

end IU13B2.Dyadic.InternalTree.Loom
