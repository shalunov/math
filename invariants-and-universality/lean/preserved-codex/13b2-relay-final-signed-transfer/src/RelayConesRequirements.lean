import RelayConesMember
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

open IU11121.Hull

noncomputable def coreCut (θ : Formula) : Formula := by
  classical
  exact if h : ∃ ψ, cutSentence ψ = θ then Classical.choose h else θ

theorem coreCut.eq (θ : Formula) : cutSentence (coreCut (cutSentence θ)) = cutSentence θ := by
  have h : ∃ ψ, cutSentence ψ = cutSentence θ := ⟨θ,rfl⟩
  rw [coreCut,dite_eq_left h]
  exact Classical.choose_spec h

theorem StrongSection.accept (s : StrongSection V U H π (l.map coreCut))
    {J : LocalProperty} (j : codesIn J) (u : request j ∈ l) : canCut V H J := by
  intro x i r m
  have h := s.inner.transitive
  have y : admitsCut V H (Classical.choose j) := by
    intro a b t w
    apply (cut_sentence h b t _).mp
    apply clausify_open H _ _ _
    · apply s.inner.axioms
      apply List.mem_append_right
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      exact ⟨coreCut (request j),List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,u,rfl⟩))))),
        congrArg clausify (coreCut.eq _)⟩
    rintro (_|n)
    · exact b
    exact w n
  obtain ⟨_,a,g⟩ := y _ i r m
  refine ⟨_,a,fun t => (g _).trans (and_congr_right fun w => ?_)⟩
  exact Classical.choose_spec j V _ h _ (in_push r m (h _ i _ w))

end IU13B2.Dyadic.InternalTree.Loom
