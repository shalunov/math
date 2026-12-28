import RelayRecordCut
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

theorem tracks_image (e : Inclusion V E) :
    tracks E (e.j B) (e.j f) (e.j F) (e.j p) ↔ tracks V B f F p := by
  constructor
  · intro h x v z k u
    obtain ⟨y,t,b⟩ := h _ _ _ ((e.graph _ _ _).mpr k) ((e.graph _ _ _).mpr u)
    obtain ⟨y',k',rfl⟩ := (read_image e).mp t
    obtain ⟨y'',b',eq⟩ := (observed_image e).mp b
    exact ⟨y',k',(e.inj _ _ eq) ▸ b'⟩
  intro h x v z k u
  obtain ⟨i,n,l,rfl,rfl⟩ := old_entries e k
  obtain ⟨y,rfl⟩ := original_end e u
  obtain ⟨w,m,t⟩ := h _ _ _ l ((e.graph _ _ _).mp u)
  exact ⟨_,(read_image e).mpr ⟨_,m,rfl⟩,(observed_image e).mpr ⟨_,t,rfl⟩⟩

theorem followsTo.image (e : Inclusion V E) (m : followsTo V X B f F a) :
    followsTo E (e.j X) (e.j B) (e.j f) (e.j F) (e.j a) := by
  intro y k h
  obtain ⟨p,i,rfl⟩ := (e.members _ _).mp k
  rw [e.mem,tracks_image]
  exact m _ i ((early_image e).mp h)

theorem recorded_image (e : Inclusion V E) (o : V.Ordinal a) (l : early V p a) :
    recorded E (e.j X) (e.j B) (e.j f) (e.j a) (e.j p) ↔ recorded V X B f a p := by
  obtain ⟨F,m,v⟩ := ledger o X B f
  have y : E.sub (e.j F) (e.j X) := by
    intro t k
    obtain ⟨_,u,rfl⟩ := (e.members _ _).mp k
    exact (e.mem _ _).mpr (m _ u)
  rw [recorded_iff (ordinal_up e o) y (v.image e) ((early_image e).mpr l),
    e.mem,recorded_iff o m v l]

end IU13B2.Dyadic.InternalTree.Loom
