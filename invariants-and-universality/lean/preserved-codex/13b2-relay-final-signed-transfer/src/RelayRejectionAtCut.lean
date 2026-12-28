import RelayShortMaster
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

def rejectionHull (V : ZFCModel.{0}) (Q L A f B k Q₀ R₀ x y τ r : V.obj) :=
  ∀ G, LocalFilter V Q L A G → r ∈ G → ∀ E : ZFCModel.{0}, ∀ e : Inclusion V E,
    ∀ G₀, Visible e G₀ (ownFilter V A f G) →
      failureIn V A f B k Q₀ R₀ x y τ r G e G₀

theorem rejection_at_cut [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty) (m : Mounted s N₀ Y₀ U₀ S₀)
    (v : vertical V B) (a : Circuit V X Y Z F) (u : V.mem i X) (d : Grid V π)
    (c : compiled V X Y K π i k) (w : constraints V D) (b : V.Map k (C V) D)
    (l : Cut V P J Q) (h : V.mem J V.omegaOne) (n : V.mem V.empty J)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn l)))
    (p₀ : V.mem p Q) (rt : realOn M τ p)
    (fail : ¬ readerConclusion sys B Q₀ R₀)
    (count : Count V J) (sc : Count V S) (ζ : Formula) (Γ : V.obj) (params : List V.obj) :
    let forms := ownDense :: (groundSteps ++ (priorRequests ++ []))
    ∃ r x y a χ H A U f Z, rejectedBy M Q₀ R₀ B k τ p r x y ∧
      Reindex V P L a χ H A U f Z forms ∧
      (∀ θ ∈ priorRequests, θ ∈ forms) ∧ V.sub J A ∧ V.mem J A ∧ V.sub S A ∧
      V.mem r A ∧ V.mem p A ∧ V.mem τ A ∧ (∀ u ∈ params, V.mem u A) ∧
      BitGuard V ζ P L Γ A ∧ rejectionHull V Q L A f B k Q₀ R₀ x y τ r ∧
      ∃ q K σ, V.mem q Q ∧ boundedRows V A Q K ∧ namesRows V A f Q K σ ∧
        ∀ I, ∀ g : Generic (internalOrder (cut_order sys.iter.orderOn l)) I, q ∈ I →
          let N := Cross.graph (cut_order sys.iter.orderOn l)
          let F := projectedHit V K I
          let e := checkInclusion N g
          LocalFilter V Q L A F ∧ Visible e (g.name σ) (ownFilter V A f F) ∧
          failureIn V A f B k Q₀ R₀ x y τ r F e (g.name σ) := by
  intro forms
  obtain ⟨r,x,y,t⟩ := pick_failure sys s m v a u d c w b l h n M p₀ rt fail
  obtain ⟨a',χ,H,A,U,f,Z',z,j',l₀,j₀,s₀,r₀,p₁,t₀,o,y',z'⟩ :=
    failure_hull sys l M count w b t sc ζ Γ params
  have cut : Cut V P (V.app f J) Q := by rw [small_ordinal_fixed z.pick.1.c j₀ h]; exact l
  have j := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ h
  obtain ⟨q,K',σ,q₀,k',g',h'⟩ := z.short_filter sys j' j j₀ l cut t.1.1 r₀
  refine ⟨_,_,_,_,_,_,_,_,_,_,t,z,j',l₀,j₀,s₀,r₀,p₁,t₀,o,y',
    z',q,K',σ,q₀,k',g',?_⟩
  intro I g m
  obtain ⟨y₀,y₁,v'⟩ := h' I g m
  exact ⟨y₀,v',z' _ y₀ y₁ _ _ _ v'⟩

end IU13B2.Dyadic.InternalTree.Loom
