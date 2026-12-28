import RelaySingleOffered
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


theorem Serviced.projection [Countable V.obj] (h : Serviced V U J B R)
    (m : V.mem i J) (k : Cut V B i A) (b : V.mem π U) (d : Grid V π)
    (M : Presentation O) (g : Generic O G) (w : LocalFilter V A R U I)
    {N : (extension M g).obj} (v : Visible (checkInclusion M g) N I)
    (W : Stock (extension M g)) :
    let e := checkInclusion M g
    let E := extension M g
    ∃ R' Y X P Q T L, edgeCut V R A R' ∧
      forcingPair E (e.j U) Y (e.j A) (e.j R') N ∧ openShelves E Y (e.j π) ∧
      localJoint E Y W X P Q T L ∧ masterJoint E Y W T L := by
  intro e E
  obtain ⟨A',R',_,_,c,j,_,s⟩ := h.slices _ (.inl m)
  obtain rfl := cut_unique k c
  obtain ⟨Y,t,_,f,u⟩ := s.sections M g d b _ (visible_local e v (j.filter w))
  obtain ⟨H,a,x,_⟩ := u [] (by simp)
  obtain ⟨X,P,Q,T,L,r,n⟩ := x.joint a W
  refine ⟨R',Y,X,P,Q,T,L,j,t,?_,r,n⟩
  intro D l
  obtain ⟨H',a',x',q,_⟩ := u [D] (by simpa using l)
  exact ⟨H',a',x',q D List.mem_cons_self⟩

end IU13B2.Dyadic.InternalTree.Loom
