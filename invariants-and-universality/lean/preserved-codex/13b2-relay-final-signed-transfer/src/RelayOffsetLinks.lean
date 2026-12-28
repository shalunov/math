import RelayOffsetTriple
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

theorem original_end (e : Inclusion V E) {x y : E.obj}
    (h : E.mem (E.ordered x y) (e.j T)) : ∃ v, e.j v = y := by
  obtain ⟨H,t,m⟩ := ground_transitive_cover V T
  have u : E.isTrans (e.j H) := by
    intro z i k j
    obtain ⟨z,b,rfl⟩ := (e.members _ _).mp i
    obtain ⟨k,c,rfl⟩ := (e.members _ _).mp j
    exact (e.mem _ _).mpr (t _ b _ c)
  obtain ⟨v,_,q⟩ := (e.members _ _).mp (Fragment.components u (u _ ((e.mem _ _).mpr m) _ h)).2
  exact ⟨v,q⟩

theorem original_permitted (e : Inclusion V E) {x : E.obj}
    (h : permitted E (e.j T) (e.j a) (imageFilter e G) x) :
    ∃ v, permitted V T a G v ∧ e.j v = x := by
  obtain ⟨_,⟨p,l,rfl⟩,b⟩ := h
  obtain ⟨Y,e₀⟩ := original_end e b
  obtain ⟨v,w⟩ : ∃ v, e.j v = x := by
    obtain ⟨H,_,m⟩ := ground_transitive_cover V Y
    have k := (e.mem _ _).mpr m
    rw [e₀] at k
    exact original_end (T := H) e k
  rw [← w,←e.ordered] at b
  exact ⟨v,⟨p,l,(e.graph _ _ _).mp b⟩,w⟩

theorem image_permitted (e : Inclusion V E) :
    permitted E (e.j T) (e.j a) (imageFilter e G) (e.j v) ↔ permitted V T a G v := by
  constructor
  · intro w
    obtain ⟨y,h,d⟩ := original_permitted e w
    exact e.inj _ _ d ▸ h
  rintro ⟨p,i,b⟩
  have q := (e.graph _ _ _).mpr b
  rw [e.ordered] at q
  exact ⟨_,(image_entry e G _).mpr i,q⟩

theorem image_linked (e : Inclusion V E) :
    linked E (e.j D) (e.j a) (imageFilter e G) (e.j v) (e.j w) ↔ linked V D a G v w := by
  refine or_congr ⟨e.inj _ _,congrArg e.j⟩ ?_
  constructor
  · rintro ⟨_,⟨p,i,rfl⟩,b⟩
    rw [←e.ordered,←e.ordered] at b
    exact ⟨p,i,(e.graph _ _ _).mp b⟩
  rintro ⟨p,i,b⟩
  have q := (e.graph _ _ _).mpr b
  rw [e.ordered,e.ordered] at q
  exact ⟨_,(image_entry e G _).mpr i,q⟩

end IU13B2.Dyadic.InternalTree.Loom
