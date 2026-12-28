import RelayAlignReal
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
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

theorem aligned_selection (sys : System V P L T D₀ φ ψ)
    (M : Presentation O) (c : Count V S) (ζ : Formula) (Γ τ : V.obj)
    (params : List V.obj) :
    let forms := ownDense :: (groundSteps ++ (priorRequests ++ (rowRequests ++ asks ciInter)))
    ∃ k χ H A U f D,
      Reindex V P L k χ H A U f D forms ∧
      ComparisonHull V P L H A U f forms footprint ∧
      ComparisonHull V P L H A U f forms [ciOffer.choose] ∧
      signRequests V H M.carrier M.edges A ∧
      BitGuard V ζ P L Γ A ∧ V.mem M.carrier A ∧ V.mem M.edges A ∧ V.mem τ A ∧ V.sub S A ∧
      (∀ x ∈ params, V.mem x A) ∧ (∀ θ ∈ priorRequests, θ ∈ forms) := by
  intro forms
  obtain ⟨B,t⟩ := tower_pool V P 8
  obtain ⟨k,χ,H,A,U,f,_,_,_,_,_,_,_,_,u,v,s,r,b,_,n,p⟩ :=
    prefix_selection sys M ζ Γ S τ c (groundSteps ++ (priorRequests ++ (rowRequests ++ asks ciInter)))
      (localSteps ++ (signedRequests ++ (footprint ++ [ciOffer.choose]))) (B :: params)
  obtain ⟨D,d⟩ := V.cartesian U U
  have w : ComparisonHull V P L H A U f forms (fragmentList ++ localSteps) := by
    refine ⟨s.1.c,s.1.cuts,?_,s.1.dense,s.1.oldOrder⟩
    intro X L i j
    obtain ⟨a,y⟩ := s.1.requests X L i j
    refine ⟨a,fun ψ h => y _ ?_⟩
    rw [←List.append_assoc]
    exact List.mem_append_left _ h
  have e : Reindex V P L k χ H A U f D forms :=
    ⟨u,d,⟨w,s.2⟩,r,n,fun _ a => List.mem_cons_of_mem _ (List.mem_append_left _ a),
      _,t,s.1.c.hull.inside _ (p _ List.mem_cons_self)⟩
  have x := (s.1.requests _ _ v.old v.edges).2
  refine ⟨_,_,_,_,_,_,_,e,?_,?_,⟨x _ ?_,x _ ?_⟩,b,v.old,v.edges,v.name,v.coords,
    fun _ i => p _ (List.mem_cons_of_mem _ i),?_⟩
  · refine ⟨s.1.c,s.1.cuts,?_,s.1.dense,s.1.oldOrder⟩
    intro X L i j
    obtain ⟨a,y⟩ := s.1.requests X L i j
    refine ⟨a,fun ψ h => y _ ?_⟩
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ h)))
  · refine ⟨s.1.c,s.1.cuts,?_,s.1.dense,s.1.oldOrder⟩
    intro X L i j
    obtain ⟨a,y⟩ := s.1.requests X L i j
    refine ⟨a,fun ψ h => y _ ?_⟩
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ h)))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (by simp [signedRequests])))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (by simp [signedRequests])))
  intro θ i
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ i))

end IU13B2.Dyadic.InternalTree.Loom
