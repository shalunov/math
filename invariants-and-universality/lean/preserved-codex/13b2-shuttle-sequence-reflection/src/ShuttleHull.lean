import ShuttleCandidate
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

theorem own_candidate [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (τ : V.obj)
    (c₀ : Count V S) (forms : List Formula) (params : List V.obj) :
    ∃ α χ H A U f N b π d r v X Y Z, Universe V α χ H ∧
      Setup M H A U f S b π τ d r v X Y Z (ownDense :: ownChild :: forms) ∧
      (∀ x ∈ params, V.mem x A) ∧ V.mem N A ∧ V.mem V.omegaTwo A ∧
      Rise.Ready V P L A ∧ candidateOrders V P L T D₀ A U f ∧
      ∃ Q, Cut V P (V.app f V.omegaTwo) Q ∧
      ∃ k Γ₀ Γ ζ, ∀ p, V.mem p P → V.mem p A →
        ∃ q n, Serves M A b π τ d r v X Y p q ∧ V.mem n V.omega ∧ V.app b n = p ∧
          Reconstruct sys M ζ k Γ₀ Γ A b π τ d r v X Y n p q ∧
          ∀ {G}, ∀ g : Generic (internalOrder sys.iter.orderOn) G, q ∈ G →
            localEvaluation M A U f p τ N g := by
  obtain ⟨D,y⟩ := Cross.digits M V.omega τ
  obtain ⟨F,u,S₀,z⟩ := schedule V M.carrier M.edges D
  obtain ⟨x,B,j,t⟩ := labels_total V M.carrier V.omega
  obtain ⟨N,w⟩ := row_name M.carrier B z.1
  obtain ⟨k,_,k₀,Γ,_,ζ,_,_,_,_,_,a⟩ := full_hull sys M
  let xs := [P,L,T,D₀,V.omegaTwo,S₀,B,x,N] ++ params
  obtain ⟨α,χ,H,A,U,f,b,π,d,r,v,X,Y,Z,h,m,l,_,e,o⟩ :=
    a S τ c₀ (ownDense :: ownChild :: forms) xs
  have i : V.mem V.omegaTwo A := e _ (by simp [xs])
  have q₁ : V.mem N A := e _ (by simp [xs])
  have s : V.mem B A := e _ (by simp [xs])
  have r₀ := m.collapse.hull.elements _ (e S₀ (by simp [xs])) z.2.2.1
  have p₀ : V.mem V.empty M.carrier := (M.valid _).mpr (blank sys.iter)
  have t₀ := labels_down m.collapse h.transitive (by simp) s (e x (by simp [xs])) m.old j t l.1 p₀
  obtain ⟨Q,Q₀⟩ := cut_exists V P (V.app f V.omegaTwo)
  refine ⟨α,χ,H,A,U,f,N,b,π,d,r,v,X,Y,Z,h,m,fun x v => e x (by simp [xs,v]),q₁,i,l,
    compare_orders m.collapse sys.iter h.transitive m.closed (by simp) i l.2.1
      (e T (by simp [xs])) (e D₀ (by simp [xs])) (e L (by simp [xs])),Q,Q₀,k,k₀,Γ,ζ,?_⟩
  intro p u g
  obtain ⟨q,n,j₀,v₀,e₀,a₀⟩ := o _ u g
  exact ⟨q,n,j₀,v₀,e₀,a₀,fun {_} y₀ b₀ => local_value M m h.transitive (by simp)
    s q₁ w t₀ y z r₀ g j₀ y₀ b₀⟩

end IU13B2.Dyadic.InternalTree.Loom
