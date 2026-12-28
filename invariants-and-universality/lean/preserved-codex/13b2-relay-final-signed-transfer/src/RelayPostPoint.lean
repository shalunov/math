import RelayPostSheets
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

variable {Y₂ π₂ T₂ L₂ X₂ P₂ Q₂ : E.obj} {W₂ : Stock E} {H₂ : Set E.obj}

theorem localJoint.start (m : localJoint V Y W X P Q T L)
    (a : openShelves V Y π) : ∃ z, V.mem z T := by
  obtain ⟨H,s,c,_⟩ := a _ m.1.space
  obtain ⟨X',P',Q',_,T',L',r,t,j,_,_,z,k,_⟩ := s.joint.2 W
  have u := s.outer.transitive _ s.inner.inside
  have h : localJoint V Y W X' P' Q' T' L' := ⟨c.first s r,c.second s r t,u _ j,
    u _ z.stock,u _ z.order,z.points,z.edges⟩
  rwa [(m.equal h).2.2.2.1]

theorem Serviced.at_point (h : Serviced V U J B R)
    (i₀ : V.mem i J) (j : V.mem (V.succ i) J ∨ V.succ i = J) (l : Cut V B (V.succ i) C₀)
    (m : localJoint E Y₂ W₂ X₂ P₂ Q₂ T₂ L₂) (a : openShelves E Y₂ π₂)
    (y : fulfilled V U C₀ R i I E Y₂ (localRead e G₀))
    (x₀ : V.mem q C₀) (z : Bank13B2.Prefix V q i r) (u : r ∈ I) :
    ∃ t, E.mem t T₂ ∧ ∀ F : Set E.obj, t ∈ F →
      (q ∈ raisedFilter V U C₀ R i I E (localRead e G₀) F ∨ q ∈ I) := by
  by_cases b : ∃ n, V.atPair q i n
  · obtain ⟨n,k⟩ := b
    have t₀ := m.valid a (y.1 _ _ ⟨x₀,k,r,u,z⟩)
    have q₀ := h.transitive _ (h.earlyIn l j) _ x₀
    have n₀ := (Fragment.components h.transitive (h.transitive _ q₀ _ k)).2
    have r₀ := h.transitive _ h.carrier _ (h.project.project
      i₀ ((l _).mp x₀).1 z).1
    exact ⟨_,t₀,fun _ v => .inl ⟨q₀,x₀,q,⟨q₀,x₀,r,n,r₀,n₀,z,k,u,v⟩,
      (cut_order h.law l).refl _ x₀⟩⟩
  obtain ⟨t,d⟩ := m.start a
  have eq : q = r := by
    apply V.laws.ext
    intro x
    rw [z]
    refine (and_iff_left_of_imp ?_).symm
    intro y
    obtain ⟨_,c,v,e,o⟩ := ((h.project _ ((l _).mp x₀).1).1 _).mp y
    have f : V.atPair q c v := (show V.mem (V.ordered c v) q from e ▸ y)
    rcases (V.mem_succ _ _).mp (((l _).mp x₀).2 c ⟨v,f⟩) with p|p
    · exact ⟨c,v,e,p⟩
    exact (b ⟨v,p ▸ f⟩).elim
  exact ⟨t,d,fun _ _ => .inr (eq.symm ▸ u)⟩

end IU13B2.Dyadic.InternalTree.Loom
