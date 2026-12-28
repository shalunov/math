import RelayRunIndex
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

theorem RouteIn.cover (r : RouteIn V P L A J f π g)
    (w : Reindex V P L k χ H A U f D forms) (o : V.Ordinal J) (a₀ : V.mem J A)
    (c : Cut V P (V.app f J) Y) (z : routeGraph V g Z)
    (l : OrderOn V P L) (h : Generic (internalOrder l) G) (e : passes V g G)
    (on' : V.Onto π V.omega A) : priorCover V P L A J Y Z G := by
  constructor
  · intro i N v
    obtain ⟨n,b,F,n₀,u⟩ := (z _ _).mp v
    have s := r.sound _ _ _ _ _ n₀ u
    obtain ⟨_,_,k,_,_⟩ := s.get w.pick.1.c.maps.1
    refine ⟨s.2.1,s.1,_,k,?_⟩
    rw [readsRows,(s.read_subset w o a₀ c).1.cut G]
    exact (s.always k l G h (e _ _ _ _ _ n₀ u)).1
  intro x x₀ j
  obtain ⟨n,n₀,v⟩ := on' _ x₀
  obtain ⟨_,_,_,_,t⟩ := r.total _ n₀
  obtain ⟨_,_,_,_,b,_,m,_⟩ := r.move _ _ _ _ _ n₀ t
  rw [v] at m
  exact ⟨_,_,(z _ _).mpr ⟨_,_,_,V.laws.infinity.1.2 _ n₀,b⟩,m j⟩

theorem RouteIn.next_hit (r : RouteIn V P L A J f π g)
    (l : OrderOn V P L) (h : Generic (internalOrder l) G) (e : passes V g G)
    (on' : V.Onto π V.omega A) (x₀ : V.mem X A) (d : DenseOn V P L X) :
    ∃ n i b N F p, V.mem n V.omega ∧ cell V g n i b N F ∧
      p ∈ projectedHit V F G ∧ V.mem p X ∧ V.mem p A := by
  obtain ⟨n,n₀,v⟩ := on' _ x₀
  obtain ⟨_,_,_,_,t⟩ := r.total _ n₀
  obtain ⟨_,_,_,_,b,_,_,m⟩ := r.move _ _ _ _ _ n₀ t
  rw [v] at m
  have m₀ := V.laws.infinity.1.2 _ n₀
  have k := e _ _ _ _ _ m₀ b
  obtain ⟨_,_,s,p,_⟩ := (r.sound _ _ _ _ _ m₀ b).active l G h k
  exact ⟨_,_,_,_,_,_,m₀,b,p,(m d l G h k _ p).1,s⟩

end IU13B2.Dyadic.InternalTree.Loom
