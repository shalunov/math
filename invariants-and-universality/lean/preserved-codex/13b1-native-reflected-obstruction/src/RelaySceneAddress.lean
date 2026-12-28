import RelaySceneRestricted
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

theorem address_fields (g : Grid V π) (a : Address V π i j k) :
    V.mem i V.omega ∧ V.mem j V.omega ∧ V.mem k V.omega := by
  obtain ⟨T,t,m,_⟩ := g
  have at₀ := address_iff.mp a
  obtain ⟨x,b,r⟩ := m.1 _ at₀
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) r
  obtain ⟨_,_,u,v,e⟩ := (t _).mp b
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  exact ⟨u,v,(m.2 _ b).1⟩

theorem address_at (g : Grid V π) (u : V.mem i V.omega) (v : V.mem j V.omega)
    (p : BorelMap V f) : Event V (fun x => Address V π i j (V.app f x)) := by
  obtain ⟨T,t,m,_⟩ := g
  have b := (t (V.ordered i j)).mpr ⟨_,_,u,v,rfl⟩
  apply (pull_event p (event_fixed (digit_is_real (m.2 _ b).1))).agree
  intro x _
  exact ⟨fun h => address_iff.mpr (h.symm ▸ (m.2 _ b).2),
    fun a => (map_at m (address_iff.mp a)).symm⟩

theorem address_row (d : Grid V π) (u : V.mem i V.omega)
    (p : BorelMap V f) (q : BorelMap V g) :
    Event V (fun x => Address V π i (V.app f x) (V.app g x)) := by
  obtain ⟨_,w⟩ := V.relate V.omega (C V) (push π (push i (push f (V.env g))))
    (fun s => V.atPair (s 4) (s 1) (s 0) ∧ ∃ z, V.atPair (s 5) (s 1) z ∧
      Address V (s 2) (s 3) (s 0) z) (by unfold Address; int16410)
  change V.Rel V.omega (C V) _ (fun j x => V.atPair f x j ∧ ∃ z, V.atPair g x z ∧
    Address V π i j z) at w
  apply (event_some w ?_).agree
  · intro x m
    constructor
    · rintro ⟨_,_,k,_,l,a⟩
      rwa [map_at p.1 k,map_at q.1 l]
    intro a
    exact ⟨_,(address_fields d a).2.1,(p.1.2 _ m).2,_,(q.1.2 _ m).2,a⟩
  intro j v
  apply ((pull_event p (event_fixed (digit_is_real v))).both (address_at d u v q)).agree
  intro x m
  exact ⟨fun ⟨a,b⟩ => ⟨a ▸ (p.1.2 _ m).2,_,(q.1.2 _ m).2,b⟩,
    fun ⟨a,_,b,c⟩ => ⟨map_at p.1 a,(map_at q.1 b).symm ▸ c⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
