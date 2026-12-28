import RelayThreadFusion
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

theorem station.ordered_read_subset (s : station V P L A J f i b N F)
    (cl : Clock V A Ω f J) (o : V.Ordinal J) (j : V.mem J A)
    (c : Cut V P (V.app f J) Y) : boundedRows V A Y N ∧ boundedRows V A Y F := by
  obtain ⟨_,_,_,c',h⟩ := s.get cl.map
  have z := cut_inside c' c (cl.order _ _ s.2.1 j (o.1 _ s.1) s.1 (.inr rfl))
  constructor
  · intro x e
    obtain ⟨_,_,u,t,rfl⟩ := h.2.1 _ e
    exact ⟨_,_,u,z _ t,rfl⟩
  intro x e
  obtain ⟨_,_,u,t,rfl⟩ := h.2.2.1 _ e
  exact ⟨_,_,u,z _ t,rfl⟩

theorem RouteIn.ordered_cover (r : RouteIn V P L A J f π g)
    (cl : Clock V A Ω f J) (o : V.Ordinal J) (a₀ : V.mem J A)
    (c : Cut V P (V.app f J) Y) (z : routeGraph V g Z)
    (l : OrderOn V P L) (h : Generic (internalOrder l) G) (e : passes V g G)
    (on' : V.Onto π V.omega A) : priorCover V P L A J Y Z G := by
  constructor
  · intro i N v
    obtain ⟨n,b,F,n₀,u⟩ := (z _ _).mp v
    have s := r.sound _ _ _ _ _ n₀ u
    obtain ⟨_,_,k,_,_⟩ := s.get cl.map
    refine ⟨s.2.1,s.1,_,k,?_⟩
    rw [readsRows,(s.ordered_read_subset cl o a₀ c).1.cut G]
    exact (s.always k l G h (e _ _ _ _ _ n₀ u)).1
  intro x x₀ j
  obtain ⟨n,n₀,v⟩ := on' _ x₀
  obtain ⟨_,_,_,_,t⟩ := r.total _ n₀
  obtain ⟨_,_,_,_,b,_,m,_⟩ := r.move _ _ _ _ _ n₀ t
  rw [v] at m
  exact ⟨_,_,(z _ _).mpr ⟨_,_,_,V.laws.infinity.1.2 _ n₀,b⟩,m j⟩

theorem RouteIn.ordered_fulfil [Countable V.obj] (r : RouteIn V P L A J ρ π g)
    (w : Reindex V P L k χ H A U f D forms) (cl : Clock V A Ω ρ J) (o : V.Ordinal J) (a₀ : V.mem J A)
    (c : Cut V P (V.app ρ J) Y) (z : routeGraph V g Z)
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
  rw [readsRows,(s.ordered_read_subset cl o a₀ c).1.cut G]
  have l' := e _ _ _ _ _ a₁ z'
  obtain ⟨Q,k⟩ := cut_exists V P j
  obtain ⟨_,_,u',_,_⟩ := s'.get cl.map
  obtain ⟨_,_,c',_,_⟩ := (r.sound _ _ _ _ _ n₀ t).get cl.map
  have h₀ := r.ordered_cohere cl it n₀ a₁ t₀ t z'
  have h₁ := r.ordered_cohere cl it m₀ a₁ t₁ v z'
  have u₀ := sub _ s'.1
  have j₀ := sub _ s.1
  have y₂ := ((cut _).mp y₁).1
  have x₀ := (it.projections.restrict _ j₀ _ _ y₂ hx).1
  have x₁ := (k _).mpr ⟨x₀,prefix_early hx⟩
  apply ((h₁.read cl.map k).2.1 _ G h l' _ x₁).mp
  obtain ⟨g',⟨d,d₁,_,d₀,_⟩,f'⟩ := s'.always u' _ G h l'
  have dp := ((h₀.read cl.map c').2.2 _ G h l' _ d₀).2 _ p₀
  obtain ⟨_,p₁,_,_,un⟩ := (r.sound _ _ _ _ _ n₀ t).active _ G h (e _ _ _ _ _ n₀ t)
  have dy := it.transitive _ _ _ d₁ (by rw [un _ p₀]; exact p₁) y₂ dp py
  obtain ⟨x',x₂⟩ := prefix_exists V d u
  have xx := earlier_prefix it x₀ (fun _ z => h₁.1 _ (prefix_early hx _ z))
  exact g'.weak _ (f' _ d₀ _ x₂) _ (w.basic.2.2.2.2.2.1 _ _ _ y₀ s.2.1 hx)
    (cut_inside k u' h₁.1 _ x₁)
    (restrict_edge it (ord_mem o s'.1) x₀ d₁
      (it.transitive _ _ _ d₁ y₂ x₀ dy (it.projections.restrict _ j₀ _ _ y₂ hx).2.1) x₂ xx)

theorem RouteIn.ordered_true_hits [Countable V.obj] (r : RouteIn V P L A J ρ π g)
    (w : Reindex V P L k χ H A U f D forms) (cl : Clock V A Ω ρ J) (o : V.Ordinal J) (a₀ : V.mem J A)
    (c : Cut V P (V.app ρ J) Y) (z : routeGraph V g Z)
    (it : Iteration V P L T D₀) (sub : V.sub J V.omegaTwo)
    (h : Generic (internalOrder it.orderOn) G) (e : passes V g G)
    (cut : Cut V P J R) (j₀ : V.mem J V.omegaTwo ∨ J = V.omegaTwo) (on' : V.Onto π V.omega A) :
    Hits V R L A (priorRows V A R Y Z G) := by
  intro X x d
  obtain ⟨Y,y,t,u⟩ := demand_at it j₀ cut w.basic.2.2.2.2.2.2.2.1 x d
  obtain ⟨_,_,_,_,_,_,n₀,m₀,p₀,p₁,p₂⟩ := r.next_hit it.orderOn h e on' y t
  obtain ⟨_,v,i,k⟩ := u _ p₁ p₂
  exact ⟨_,r.ordered_fulfil w cl o a₀ c z it sub h e cut n₀ m₀ p₀ i (d.1 _ v) k,i,v⟩

end IU13B2.Dyadic.InternalTree.Loom
