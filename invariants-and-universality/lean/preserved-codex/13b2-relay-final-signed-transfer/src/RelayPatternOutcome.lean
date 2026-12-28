import RelayPatternConcrete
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

variable {r r' : GraphReader V}

def namedSign (M : Presentation O) (g : Generic O G) (π z x τ : V.obj) (β : Prop) :=
  let e := checkInclusion M g
  pairReal (extension M g) (e.j π) (e.j z) (e.j x) (g.name τ) ↔ β

theorem readsGraph.sound (a : readsGraph M r Q₀ R₀ p q τ) (g : Generic O G)
    (m : V.mem x (C V)) (n : V.mem y (C V))
    (h : codedRun M g r π z x y β) :
    p ∈ G ∧ rootValue V Q₀ R₀ G x y ∧ namedSign M g π z x τ β := by
  obtain ⟨K,b,v,t,w,f,i,h',u⟩ := h
  obtain ⟨_,j,s⟩ := (a.2.2 g).2.2 _ _ _ _ w f
  unfold namedSign
  exact ⟨(j i).1,(s _ _ m n).mpr h',by rw [(j i).2]; exact u⟩

theorem readsGraph.completes (a : readsGraph M r Q₀ R₀ p q τ) (g : Generic O G)
    (m : V.mem x (C V)) (n : V.mem y (C V)) (i : q ∈ G)
    (v₀ : rootValue V Q₀ R₀ G x y) (z₀ : namedSign M g π z x τ β) :
    codedRun M g r π z x y β := by
  obtain ⟨⟨K,b,v,w⟩,⟨t,f⟩,s⟩ := a.2.2 g
  obtain ⟨u,j,l⟩ := s _ _ _ _ w f
  refine ⟨K,b,v,t,w,f,u i,(l _ _ m n).mp v₀,?_⟩
  rw [←(j (u i)).2]
  exact z₀

theorem codedRun.possible (a : readsGraph M r Q₀ R₀ p q τ) (g : Generic O G)
    (h : codedRun M g r π z x y β) : codedPossible M r π z x y β := by
  obtain ⟨s,h₀⟩ := check_args M r π z
  obtain ⟨u,j⟩ := labels_total V M.carrier x
  obtain ⟨v,k⟩ := labels_total V M.carrier y
  obtain ⟨w,m,b⟩ := (checked_probe M g r h₀ j k (a.2.2 g).1 β).mp h
  exact ⟨_,g.valid _ m,fun {_} g i =>
    (checked_probe M g r h₀ j k (a.2.2 g).1 β).mpr ⟨w,i,b⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
