import RelayRaise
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

theorem active_prefix_image (e : Inclusion V E) :
    Bank13B2.Prefix E (e.j p) (e.j a) (e.j q) ↔ Bank13B2.Prefix V p a q := by
  constructor
  · intro h t
    rw [← e.mem t q,h,e.mem]
    constructor
    · rintro ⟨i,x,y,r,k⟩
      have j := (e.mem _ _).mpr i
      rw [r] at j
      obtain ⟨s,v,_,rfl,rfl⟩ := port_pair e j
      exact ⟨i,_,_,e.inj _ _ (r.trans (e.ordered _ _).symm),(e.mem _ _).mp k⟩
    rintro ⟨i,x,y,rfl,k⟩
    exact ⟨i,_,_,e.ordered _ _,(e.mem _ _).mpr k⟩
  intro h t
  constructor
  · intro m
    obtain ⟨x,i,rfl⟩ := (e.members _ _).mp m
    obtain ⟨k,a,v,rfl,s⟩ := (h _).mp i
    exact ⟨(e.mem _ _).mpr k,_,_,e.ordered _ _,(e.mem _ _).mpr s⟩
  rintro ⟨m,x,v,rfl,k⟩
  obtain ⟨s,y,i,rfl,rfl⟩ := port_pair e m
  rw [← e.ordered]
  exact (e.mem _ _).mpr ((h _).mpr ⟨i,_,_,rfl,(e.mem _ _).mp k⟩)

theorem visible_read (e : Inclusion V E) (m : Visible e G₀ G) (p : V.obj) :
    E.mem (e.j p) G₀ ↔ p ∈ G := by
  rw [m]
  exact ⟨fun ⟨_,i,t⟩ => e.inj _ _ t ▸ i,fun i => ⟨_,i,rfl⟩⟩

theorem uncollapse_visible (c : Collapse V H A U f forms)
    (m : Visible e G₀ (ownFilter V A f G)) : InternalTrace e A G := by
  obtain ⟨X,b⟩ := E.cut (e.j A) (push (e.j f) (E.env G₀))
    (fun r => ∃ y, E.atPair (r 1) (r 0) y ∧ E.mem y (r 2)) (by int16410)
  refine ⟨_,fun y i => (b _).trans ?_⟩
  rw [← own_iff c i,← visible_read e m]
  constructor
  · rintro ⟨_,x,k,t⟩
    obtain ⟨_,_,u,h',rfl⟩ := port_pair e k
    rw [e.inj _ _ h'] at u
    rw [map_at c.maps.1 u]
    exact t
  exact fun h => ⟨(e.mem _ _).mpr i,_,(e.graph _ _ _).mpr (c.maps.1.2 _ i).2,h⟩

end IU13B2.Dyadic.InternalTree.Loom
