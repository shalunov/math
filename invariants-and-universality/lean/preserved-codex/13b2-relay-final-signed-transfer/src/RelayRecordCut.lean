import RelayRecordIndicates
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

theorem old_entries (e : Inclusion V E) {x y : E.obj} (h : E.atPair (e.j p) x y) :
    ∃ i v, V.atPair p i v ∧ e.j i = x ∧ e.j v = y := by
  obtain ⟨H,t,m⟩ := ground_transitive_cover V p
  have u := trans_image e t
  obtain ⟨r,s⟩ := Fragment.components u (u _ ((e.mem _ _).mpr m) _ h)
  obtain ⟨i,_,rfl⟩ := (e.members _ _).mp r
  obtain ⟨v,_,rfl⟩ := (e.members _ _).mp s
  exact ⟨i,v,(e.graph _ _ _).mp h,rfl,rfl⟩

theorem early_image (e : Inclusion V E) : early E (e.j p) (e.j a) ↔ early V p a := by
  constructor
  · rintro h x ⟨v,r⟩
    exact (e.mem _ _).mp (h _ ⟨_,(e.graph _ _ _).mpr r⟩)
  rintro h x ⟨v,r⟩
  obtain ⟨_,_,k,rfl,_⟩ := old_entries e r
  exact (e.mem _ _).mpr (h _ ⟨_,k⟩)

theorem cut_image (e : Inclusion V E) (c : Cut V P a Q) : Cut E (e.j P) (e.j a) (e.j Q) := by
  intro x
  constructor
  · intro i
    obtain ⟨p,m,rfl⟩ := (e.members _ _).mp i
    exact ⟨(e.mem _ _).mpr ((c p).mp m).1,(early_image e).mpr ((c p).mp m).2⟩
  rintro ⟨i,m⟩
  obtain ⟨p,k,rfl⟩ := (e.members _ _).mp i
  exact (e.mem _ _).mpr ((c _).mpr ⟨k,(early_image e).mp m⟩)

theorem read_image (e : Inclusion V E) {z : E.obj} :
    readsBefore E (e.j F) (e.j i) (e.j v) z ↔ ∃ y, readsBefore V F i v y ∧ e.j y = z := by
  obtain ⟨Q,q⟩ := cut_exists V F i
  rw [readsBefore.only (cut_image e q),←interpret_lift]
  exact ⟨fun h => ⟨_,(readsBefore.only q).mpr rfl,h⟩,fun ⟨_,k,h⟩ =>
    (congrArg e.j ((readsBefore.only q).mp k)).trans h⟩

theorem observed_image (e : Inclusion V E) {z : E.obj} :
    observedAt E (e.j F) (e.j i) z ↔ ∃ y, observedAt V F i y ∧ e.j y = z := by
  constructor
  · rintro ⟨r,w,m,u,t⟩
    obtain ⟨p,k,rfl⟩ := (e.members _ _).mp m
    obtain ⟨v,eq⟩ := original_end e u
    subst w
    obtain ⟨y,h,l⟩ := (read_image e).mp t
    exact ⟨y,⟨p,v,k,(e.graph _ _ _).mp u,h⟩,l⟩
  rintro ⟨y,⟨p,v,k,u,h⟩,rfl⟩
  exact ⟨_,_,(e.mem _ _).mpr k,(e.graph _ _ _).mpr u,(read_image e).mpr ⟨_,h,rfl⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
