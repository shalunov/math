import RelayRunCover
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

theorem cell_max (r : RouteIn V P L A J f π g) (n₀ : V.mem n V.omega) (m₀ : V.mem m V.omega) :
    ∃ a i b N F, V.mem a V.omega ∧ V.sub n a ∧ V.sub m a ∧ cell V g a i b N F := by
  rcases compare_indices n₀ m₀ with t|t
  · obtain ⟨_,_,_,_,u⟩ := r.total _ m₀
    exact ⟨_,_,_,_,_,m₀,t,refl _,u⟩
  obtain ⟨_,_,_,_,u⟩ := r.total _ n₀
  exact ⟨_,_,_,_,_,n₀,refl _,t,u⟩

theorem RouteIn.fulfil [Countable V.obj] (r : RouteIn V P L A J f π g)
    (w : Reindex V P L k χ H A U f D forms) (o : V.Ordinal J) (a₀ : V.mem J A)
    (c : Cut V P (V.app f J) Y) (z : routeGraph V g Z)
    (it : Iteration V P L T D₀) (sub : V.sub J V.omegaTwo)
    (h : Generic (internalOrder it.orderOn) G) (e : passes V g G)
    (cut : Cut V P J R)
    (n₀ : V.mem n V.omega) (t : cell V g n i b N F)
    (p₀ : p ∈ projectedHit V F G)
    (y₀ : V.mem y A) (y₁ : V.mem y R) (py : V.atPair L p y) :
    y ∈ priorRows V A R Y Z G := by
  refine ⟨y₀,y₁,?_⟩
  intro j K k₀ x hx
  obtain ⟨m,q,B,m₀,v⟩ := (z _ _).mp k₀
  obtain ⟨a,u,l,Z',F',a₁,t₀,t₁,z'⟩ := cell_max r n₀ m₀
  have s := r.sound _ _ _ _ _ m₀ v
  have s' := r.sound _ _ _ _ _ a₁ z'
  rw [readsRows,(s.read_subset w o a₀ c).1.cut G]
  have l' := e _ _ _ _ _ a₁ z'
  obtain ⟨Q,k⟩ := cut_exists V P j
  obtain ⟨_,_,u',_,_⟩ := s'.get w.pick.1.c.maps.1
  obtain ⟨_,_,c',_,_⟩ := (r.sound _ _ _ _ _ n₀ t).get w.pick.1.c.maps.1
  have h₀ := r.cohere w it sub n₀ a₁ t₀ t z'
  have h₁ := r.cohere w it sub m₀ a₁ t₁ v z'
  have u₀ := sub _ s'.1
  have j₀ := sub _ s.1
  have y₂ := ((cut _).mp y₁).1
  have x₀ := (it.projections.restrict _ j₀ _ _ y₂ hx).1
  have x₁ := (k _).mpr ⟨x₀,prefix_early hx⟩
  apply ((h₁.read w.pick.1.c.maps.1 k).2.1 _ G h l' _ x₁).mp
  obtain ⟨g',⟨d,d₁,_,d₀,_⟩,f'⟩ := s'.always u' _ G h l'
  have dp := ((h₀.read w.pick.1.c.maps.1 c').2.2 _ G h l' _ d₀).2 _ p₀
  obtain ⟨_,p₁,_,_,un⟩ := (r.sound _ _ _ _ _ n₀ t).active _ G h (e _ _ _ _ _ n₀ t)
  have dy := it.transitive _ _ _ d₁ (by rw [un _ p₀]; exact p₁) y₂ dp py
  obtain ⟨x',x₂⟩ := prefix_exists V d u
  have xx := earlier_prefix it x₀ (fun _ z => h₁.1 _ (prefix_early hx _ z))
  exact g'.weak _ (f' _ d₀ _ x₂) _ (w.basic.2.2.2.2.2.1 _ _ _ y₀ s.2.1 hx)
    (cut_inside k u' h₁.1 _ x₁)
    (restrict_edge it (ord_mem o s'.1) x₀ d₁
      (it.transitive _ _ _ d₁ y₂ x₀ dy (it.projections.restrict _ j₀ _ _ y₂ hx).2.1) x₂ xx)

end IU13B2.Dyadic.InternalTree.Loom
