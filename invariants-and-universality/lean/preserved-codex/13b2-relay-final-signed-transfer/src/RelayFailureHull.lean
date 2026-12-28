import RelayFailureFact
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

def failureIn (V : ZFCModel.{0}) (A f B k Q₀ R₀ x y τ r : V.obj)
    (G : Set V.obj) (e : Inclusion V E) (G₀ : E.obj) :=
  r ∈ G ∧ rootValue V Q₀ R₀ G x y ∧
    E.mem (localValue e G₀ f τ) (C E) ∧
    (testPoint E (e.j (V.app k x)) (localValue e G₀ f τ) ↔ ¬ V.atPair B x y) ∧
    V.mem x A ∧ V.mem y A

theorem failure_hull [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (l : Cut V P J Q) (M : Presentation (internalOrder (cut_order sys.iter.orderOn l)))
    (j : Count V J) (cc : constraints V D) (b : V.Map k (C V) D)
    (h : rejectedBy M Q₀ R₀ B k τ p r x y)
    (sc : Count V S) (ζ : Formula) (Γ : V.obj) (params : List V.obj) :
    let forms := ownDense :: (groundSteps ++ (priorRequests ++ []))
    ∃ a χ H A U f Z, Reindex V P L a χ H A U f Z forms ∧
      (∀ θ ∈ priorRequests, θ ∈ forms) ∧ V.sub J A ∧ V.mem J A ∧ V.sub S A ∧
      V.mem r A ∧ V.mem p A ∧ V.mem τ A ∧ (∀ u ∈ params, V.mem u A) ∧
      BitGuard V ζ P L Γ A ∧
      ∀ G, LocalFilter V Q L A G → r ∈ G → ∀ E : ZFCModel.{0}, ∀ e : Inclusion V E,
        ∀ G₀, Visible e G₀ (ownFilter V A f G) → failureIn V A f B k Q₀ R₀ x y τ r G e G₀ := by
  intro forms
  obtain ⟨rp,x₀,y₀,u,⟨w,_,rw,w₀,w₁,w₂⟩,fail⟩ := h
  obtain ⟨X,R,K,i,Y,g,t,i₀,a⟩ := cc _ (b.2 _ x₀).1
  obtain ⟨S',v,n⟩ := Bank13B2.count_union sc j
  obtain ⟨S'',v',n'⟩ := Bank13B2.count_union v a.1
  let ls := [X,R,K,r,p,w,x,y,J]
  obtain ⟨a',χ,H,A,U,f,Z,z,sign,bit,m,e,τ₀,sz,p',req⟩ :=
    signed_selection sys M v' ζ Γ τ [] (ls ++ params)
  have f' (u) (i : u ∈ ls) := p' u (List.mem_append_left _ i)
  have b₀ : V.sub S' A := fun _ h => sz _ ((n' _).mpr (.inl h))
  have c₀ : V.sub X A := fun _ h => sz _ ((n' _).mpr (.inr h))
  refine ⟨_,_,_,_,_,_,_,z,req,fun _ h => b₀ _ ((n _).mpr (.inr h)),f' _ (by simp [ls]),
    fun _ h => b₀ _ ((n _).mpr (.inl h)),f' _ (by simp [ls]),f' _ (by simp [ls]),
    τ₀,fun _ i => p' _ (List.mem_append_right _ i),bit,?_⟩
  intro G l₀ r₀ E j G₀ vis
  have i' := z.cut_slice l sys.iter.orderOn M m e l₀
  have z' := i'.point z.high m z.pick.2.1 z.prod vis c₀
    (f' X (by simp [ls])) (f' R (by simp [ls])) (f' K (by simp [ls]))
    a i₀ τ₀ r₀ u sign (β := ¬ V.atPair B x y) (by
      intro I g h
      rw [← t]
      exact fail _ g h)
  refine ⟨r₀,⟨w,⟨l₀.weak _ r₀ w (f' _ (by simp [ls])) rw.2.1 rw.2.2,w₀⟩,_,w₁,w₂⟩,z'.1,
    ?_,f' _ (by simp [ls]),f' _ (by simp [ls])⟩
  rw [t]
  exact z'.2

end IU13B2.Dyadic.InternalTree.Loom
