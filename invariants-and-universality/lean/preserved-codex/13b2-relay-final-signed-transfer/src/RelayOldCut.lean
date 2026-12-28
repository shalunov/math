import RelayOldMove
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

theorem residual_below (k : Cut V R x U) {X Y : E.obj} (w : Residual V R a I e X)
    (m : Residual V U a I e Y) : Cut E X (e.j x) Y := by
  intro p
  constructor
  · intro n
    obtain ⟨q,⟨d,f⟩,rfl⟩ := (m _).mp n
    have t := (k q).mp d
    exact ⟨(w.old _).mpr ⟨t.1,f⟩,(early_image e).mpr t.2⟩
  rintro ⟨n,l⟩
  obtain ⟨q,⟨d,f⟩,rfl⟩ := (w _).mp n
  exact (m.old q).mpr ⟨(k q).mpr ⟨d,(early_image e).mp l⟩,f⟩

theorem old_segment {Y : E.obj} (m : Residual V U a I e Y)
    (k : ∀ p ∈ G, InFibre V R a I p) :
    segment E (imageFilter e G) Y = imageFilter e (segment V G U) := by
  ext p
  constructor
  · rintro ⟨⟨y,n,rfl⟩,l⟩
    exact ⟨_,⟨n,((m.old y).mp l).1⟩,rfl⟩
  rintro ⟨q,⟨j,r⟩,rfl⟩
  exact ⟨⟨q,j,rfl⟩,(m.old q).mpr ⟨r,(k q j).2⟩⟩

theorem old_keeps {Y : E.obj} (s : segment E (imageFilter e G) Y = imageFilter e (segment V G U))
    (k : keepsSlots V G U x) : keepsSlots E (imageFilter e G) Y (e.j x) := by
  rintro i p v l ⟨q,r,rfl⟩ m
  obtain ⟨y,t,h,rfl,rfl⟩ := old_entries e m
  obtain ⟨z,j,n⟩ := k _ _ _ ((e.mem _ _).mp l) r h
  rw [s]
  exact ⟨_,⟨z,j,rfl⟩,(e.graph _ _ _).mpr n⟩

end IU13B2.Dyadic.InternalTree.Loom
