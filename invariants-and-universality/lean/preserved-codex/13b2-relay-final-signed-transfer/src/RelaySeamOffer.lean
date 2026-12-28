import RelaySeamSelected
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

theorem Serving.dense_screen (h : Serving V U J B R) (k : Cut V B i Q) (m : V.mem i J)
    (d : V.mem D U) (e : DenseOn V B R D) (p₀ : V.mem p B) (l : Bank13B2.Prefix V p i x) :
    ∃ A, V.mem A U ∧ DenseOn V Q R A ∧ ∀ t, V.mem t A →
      Bank13B2.common V Q R x t → screens V Q R p i D t := by
  obtain ⟨x₀,_,_,b⟩ := h.project.project m p₀ l
  have u := (k _).mpr ⟨x₀,prefix_early l⟩
  obtain ⟨A,n,w⟩ := h.screen k m d p₀ u
  refine ⟨A,n,⟨fun _ t => ((w _).mp t).1,?_⟩,fun _ t z => ((w _).mp t).2.resolve_left
    (fun no => no z)⟩
  intro t v
  obtain ⟨a,j⟩ := (k _).mp v
  by_cases g : Bank13B2.common V Q R x t
  · obtain ⟨s,o,f,q⟩ := g
    obtain ⟨s₀,s₁⟩ := (k _).mp o
    obtain ⟨r,r₀,r₁,r₂⟩ := (b _ s₀ s₁).2 f
    obtain ⟨y,y₀,y₁⟩ := e.2 _ r₀
    have y₂ := e.1 _ y₀
    obtain ⟨z,pz⟩ := prefix_exists V y i
    obtain ⟨z₀,_,_,c⟩ := h.project.project m y₂ pz
    have z₁ := (k _).mpr ⟨z₀,prefix_early pz⟩
    exact ⟨z,(w _).mpr ⟨z₁,.inr ⟨y,y₀,h.law.transitive _ _ _ y₂ r₀ p₀ y₁ r₁,
      z,z₁,pz,h.law.refl z z₀⟩⟩,(c _ a j).1 (h.law.transitive _ _ _ y₂ r₀ a y₁
        (h.law.transitive _ _ _ r₀ s₀ a r₂ q))⟩
  exact ⟨t,(w _).mpr ⟨v,.inl g⟩,h.law.refl _ a⟩

theorem Serving.take (h : Serving V U J B R) (k : Cut V B i Q) (m : V.mem i J)
    (d : V.mem D U) (e : DenseOn V B R D) (p₀ : V.mem p B) (l : Bank13B2.Prefix V p i x)
    (f : LocalFilter V Q R U G) (o : x ∈ G) :
    ∃ y, V.mem y D ∧ V.atPair R y p ∧ ∃ u ∈ G, Bank13B2.Prefix V y i u := by
  obtain ⟨A,n,z,c⟩ := h.dense_screen k m d e p₀ l
  obtain ⟨t,g,_,w⟩ := f.meets _ n z
  obtain ⟨r,r₀,r₁,r₂⟩ := f.directed _ o _ g
  obtain ⟨y,b,s,u,v,a,j⟩ := c _ w ⟨r,(f.inside _ r₀).2,r₁,r₂⟩
  exact ⟨y,b,s,u,f.weak _ g _ (h.transitive _ h.carrier _ ((k _).mp v).1) v j,a⟩

end IU13B2.Dyadic.InternalTree.Loom
