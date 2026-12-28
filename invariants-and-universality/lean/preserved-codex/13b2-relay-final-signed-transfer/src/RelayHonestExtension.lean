import RelayHonestChoose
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

theorem raisedDense (e : Inclusion V E) (d : DenseOn E (e.j P) (e.j L) (e.j D)) :
    DenseOn V P L D := by
  refine ⟨fun x i => (e.mem _ _).mp (d.1 _ ((e.mem _ _).mpr i)),?_⟩
  intro p m
  obtain ⟨q,k,l⟩ := d.2 _ ((e.mem _ _).mpr m)
  obtain ⟨_,i,rfl⟩ := (e.members _ _).mp k
  exact ⟨_,i,(e.graph _ _ _).mp l⟩

theorem visible_local (e : Inclusion V E) (v : Visible e G₀ G)
    (h : LocalFilter V P L U G) :
    LocalFilter E (e.j P) (e.j L) (e.j U) (SetOf E G₀) := by
  have up (p) (k : p ∈ G) : e.j p ∈ SetOf E G₀ := (v _).mpr ⟨_,k,rfl⟩
  constructor
  · intro p i
    obtain ⟨_,m,rfl⟩ := (v _).mp i
    exact ⟨(e.mem _ _).mpr (h.inside _ m).1,(e.mem _ _).mpr (h.inside _ m).2⟩
  · obtain ⟨_,i⟩ := h.inhabited
    exact ⟨_,up _ i⟩
  · intro p i q j b d
    obtain ⟨_,m,rfl⟩ := (v _).mp i
    obtain ⟨_,k,rfl⟩ := (e.members _ _).mp j
    exact up _ (h.weak _ m _ k ((e.mem _ _).mp b) ((e.graph _ _ _).mp d))
  · intro p i q j
    obtain ⟨_,m,rfl⟩ := (v _).mp i
    obtain ⟨_,k,rfl⟩ := (v _).mp j
    obtain ⟨_,a,b,d⟩ := h.directed _ m _ k
    exact ⟨_,up _ a,(e.graph _ _ _).mpr b,(e.graph _ _ _).mpr d⟩
  intro D i w
  obtain ⟨_,m,rfl⟩ := (e.members _ _).mp i
  obtain ⟨_,b,c,d⟩ := h.meets _ m (raisedDense e w)
  exact ⟨_,up _ b,(e.mem _ _).mpr c,(e.mem _ _).mpr d⟩

theorem visible_bits (e : Inclusion V E) (v : Visible e G₀ G) :
    ByWitness E (e.j B) G₀ (e.j a) (e.j n) ↔ observedBits V B G a n := by
  rw [wire_filter]
  constructor
  · rintro ⟨p,i,q,j,w⟩
    obtain ⟨_,m,rfl⟩ := (v _).mp i
    obtain ⟨_,k,rfl⟩ := (v _).mp j
    exact ⟨_,m,_,k,(wire_up e _ _ _ _ _).mp w⟩
  exact fun ⟨_,i,_,j,w⟩ =>
    ⟨_,(v _).mpr ⟨_,i,rfl⟩,_,(v _).mpr ⟨_,j,rfl⟩,(wire_up e _ _ _ _ _).mpr w⟩

end IU13B2.Dyadic.InternalTree.Loom
