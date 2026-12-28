import ShuttleLiftResult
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

theorem same_stage_alternative [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀)
    (v₀ : vertical V B) (a₀ : Circuit V X Y Z F) (u₀ : V.mem i X) (d₀ : Grid V π)
    (c₀ : compiled V X Y K π i k) (w : constraints V D) (b₀ : V.Map k (C V) D)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g₀ : Generic (internalOrder sys.iter.orderOn) G)
    {t : (extension M g₀).obj} (ht : GraphTrace V Q₀ R₀ B k G (checkInclusion M g₀) t) :
    readerConclusion sys B Q₀ R₀ ∨
    ∃ τ p, g₀.name τ = t ∧ p ∈ G ∧ TraceCondition M Q₀ R₀ B k τ p ∧
    ∀ S, Count V S → ∀ params : List V.obj,
    ∃ α χ H A U f N b π' d r v X' Y' Z', Universe V α χ H ∧
      Setup M H A U f S b π' τ d r v X' Y' Z' [ownDense,ownChild,ownApp,ownLive] ∧
      V.mem B A ∧ V.mem k A ∧ V.mem p A ∧ (∀ x ∈ params, V.mem x A) ∧
      V.mem N A ∧ V.mem V.omegaTwo A ∧ Rise.Ready V P L A ∧
      candidateOrders V P L T D₀ A U f ∧ (¬ V.mem (V.app f V.omegaTwo) A) ∧ slotLaw V A f Q₀ R₀ ∧
      ∃ Q, ∃ cut : Cut V P (V.app f V.omegaTwo) Q, (¬ V.sub Q (V.app f P)) ∧
      ∃ q q₀ n m' Γ₀ Γ ζ, Serves M A b π' τ d r v X' Y' p q ∧ V.mem n V.omega ∧ V.app b n = p ∧
        Reconstruct sys M ζ m' Γ₀ Γ A b π' τ d r v X' Y' n p q ∧
        Bank13B2.Prefix V q (V.app f V.omegaTwo) q₀ ∧ Reading.Master V Q L A q₀ ∧
        comparisonFailure V Q₀ R₀ A U f B k τ N p q q₀ Q L M (Cross.graph (cut_order sys.iter.orderOn cut)) := by
  by_cases fail : readerConclusion sys B Q₀ R₀
  · exact .inl fail
  right
  obtain ⟨τ,rfl⟩ := as_name g₀ t
  obtain ⟨p,j,h⟩ := trace_condition M g₀ b₀ ht
  refine ⟨τ,p,rfl,j,h,?_⟩
  intro S cnt params
  obtain ⟨W⟩ := stock_exists V
  obtain ⟨xs,y⟩ := linked_cut s m W w b₀ B
  obtain ⟨α,χ,H,A,U,f,N,b,π',d,r,v,X',Y',Z',a,l,e,i₀,i₁,t₁,o,t₂,z,Q,cut,n,_,m',Γ₀,Γ,ζ,u⟩ :=
    common_candidate sys s m W M τ cnt [] (xs ++ B :: k :: p :: params)
  have p₀ := e p (by simp)
  obtain ⟨q,k₀,s₀,t₀,u₁,j₀,r₀⟩ := u p h.1 p₀
  obtain ⟨q₀,pr⟩ := prefix_exists V q (V.app f V.omegaTwo)
  have master := (master_graph sys.iter.orderOn M).mp s₀.1
  obtain ⟨a₁,g₁,_⟩ := own_height l.collapse i₁
  have o₁ := ord_mem V.laws.omegaOne_spec.1.1 a₁
  have i₂ := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ a₁
  have eq : ∀ {G'}, Generic (internalOrder (cut_order sys.iter.orderOn cut)) G' → q₀ ∈ G' →
      readOnCut V L A U f Q₀ R₀ B k G' := fun {_} => y l.collapse a.transitive (by simp) (by simp) (by simp)
    (fun _ v => e _ (List.mem_append_left _ v)) t₁ master o₁ g₁ cut pr
  exact ⟨α,χ,H,A,U,f,N,b,π',d,r,v,X',Y',Z',a,l,e _ (by simp),e _ (by simp),p₀,
    fun _ v => e _ (by simp [v]),i₀,i₁,t₁,o,t₂,z,Q,cut,n,q,q₀,k₀,m',Γ₀,Γ,ζ,s₀,t₀,u₁,j₀,
    pr,restrict_master sys.iter t₁ master i₂ cut pr,
    failure_at sys s m v₀ a₀ u₀ d₀ c₀ w b₀ M h a₁ g₁ cut pr s₀.2.1 eq r₀ fail⟩

end IU13B2.Dyadic.InternalTree.Loom
