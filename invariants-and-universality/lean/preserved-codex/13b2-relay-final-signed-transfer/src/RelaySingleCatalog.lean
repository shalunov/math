import RelaySingleUnique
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


theorem localJoint.domain (m : localJoint V Y W X P Q T L) (a : openShelves V Y π) :
    TripleDomain V Y P Q T L := by
  obtain ⟨r,_,_,i,j,k,l⟩ := id m
  refine ⟨i,j,k,l,?_,?_⟩
  · intro D d
    obtain ⟨H,s,c,n⟩ := a _ d
    obtain ⟨_,_,_,h⟩ := m.at_shelf s c
    obtain ⟨z,b,v⟩ := h.flip D n
    exact ⟨z,r.model.transitive _ s.inner.inside _ b,v⟩
  intro D x d u
  obtain ⟨H,s,c,n⟩ := a _ d
  obtain ⟨_,_,_,h⟩ := m.at_shelf s c
  obtain ⟨z,b,v⟩ := h.tests D x n u
  exact ⟨z,r.model.transitive _ s.inner.inside _ b,v⟩

theorem localJoint.coupling (m : localJoint V Y W X P Q T L)
    (a : openShelves V Y π) (p₀ : V.mem p T) (q₀ : V.mem q T) :
    coupling V V.omega X p q ↔ V.atPair L p q := by
  obtain ⟨H,s,c,_⟩ := a _ m.1.space
  obtain ⟨r,_,_,z⟩ := m.at_shelf s c
  have i := s.inner.transitive _ z.stock
  exact (coupling_exact ⟨s.basis,r.points⟩ (i _ p₀) (i _ q₀)).trans
    (z.edges.2 _ _ p₀ q₀).symm

end IU13B2.Dyadic.InternalTree.Loom
