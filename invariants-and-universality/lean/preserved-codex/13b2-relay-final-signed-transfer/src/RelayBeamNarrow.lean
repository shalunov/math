import RelayBeamSupply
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


theorem local_sheet (m : V.mem Y H) (h : V.isTrans H) (n : V.mem N H)
    (u : ∀ p, V.mem p Y → ∀ x, Bank13B2.Prefix V p i x → V.mem x H) :
    drawnSheet V H i Y D N ↔ Rise.Sheet V i Y Y D N := by
  constructor
  · intro a y z
    constructor
    · intro b
      obtain ⟨c,d⟩ := Fragment.components h (h _ n _ b)
      obtain ⟨p,_,t⟩ := (a _ c _ d).mp b
      exact ⟨_,t⟩
    rintro ⟨p,k⟩
    have r := h _ m _ k.1
    have y₀ := (Fragment.components h (h _ r _ k.2.2.2.1)).2
    exact (a _ y₀ _ (u _ k.1 _ k.2.2.2.2)).mpr ⟨p,r,k⟩
  intro a y _ z _
  rw [a]
  exact ⟨fun ⟨p,k⟩ => ⟨_,h _ m _ k.1,k⟩,fun ⟨_,_,t⟩ => ⟨_,t⟩⟩

theorem drawn_image (e : Inclusion V E) :
    drawnSheet E (e.j H) (e.j i) (e.j Y) (e.j D) (e.j N) ↔ drawnSheet V H i Y D N := by
  have a (x y z) : Located E (e.j i) (e.j Y) (e.j Y) (e.j D) (e.j x) (e.j y) (e.j z) ↔
      Located V i Y Y D x y z := by
    unfold Located
    simp only [e.mem,e.graph,active_prefix_image e]
  constructor
  · intro h v b r c
    rw [←e.graph,h _ ((e.mem _ _).mpr b) _ ((e.mem _ _).mpr c)]
    constructor
    · rintro ⟨x,j,d⟩
      obtain ⟨p,k,rfl⟩ := (e.members _ _).mp j
      exact ⟨_,k,(a _ _ _).mp d⟩
    exact fun ⟨x,j,d⟩ => ⟨_,(e.mem _ _).mpr j,(a _ _ _).mpr d⟩
  intro h v b r c
  obtain ⟨x,j,rfl⟩ := (e.members _ _).mp b
  obtain ⟨y,k,rfl⟩ := (e.members _ _).mp c
  rw [e.graph,h _ j _ k]
  constructor
  · exact fun ⟨x,j,d⟩ => ⟨_,(e.mem _ _).mpr j,(a _ _ _).mpr d⟩
  rintro ⟨p,s,d⟩
  obtain ⟨t,u,rfl⟩ := (e.members _ _).mp s
  exact ⟨_,u,(a _ _ _).mp d⟩

end IU13B2.Dyadic.InternalTree.Loom
