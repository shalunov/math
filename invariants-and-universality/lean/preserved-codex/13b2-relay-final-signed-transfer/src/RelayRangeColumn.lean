import RelayReachGuard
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

theorem linked_parts (V : ZFCModel.{0}) (π r D s T f : V.obj) :
    columnLink V π r D s T f ↔
    V.mem f (C V) ∧ (∀ i, V.mem i D → ∃ j, V.mem j T ∧ Bit V π f i j) ∧
    (∀ j, V.mem j T → ∃ i, V.mem i D ∧ Bit V π f i j) ∧
    ∀ i j, V.mem i D → V.mem j T → Bit V π f i j → ∀ k m,
      V.mem k D → V.mem m T → Bit V π f k m → (Bit V π r k i ↔ Bit V π s m j) :=
  ⟨fun h => ⟨h.real,h.forward,h.backward,h.paired⟩,
    fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩

theorem oldLink (e : Inclusion V E) (π r D s T f : V.obj) :
    columnLink E (e.j π) (e.j r) (e.j D) (e.j s) (e.j T) (e.j f) ↔
      columnLink V π r D s T f := by
  simp only [linked_parts,lift_real,oldAll1,oldAll2,oldSome1,old_bit]

theorem Recordable.link (V : ZFCModel.{0}) (π r D t T f : Nat) :
    Recordable V (fun s => columnLink V (s π) (s r) (s D) (s t) (s T) (s f)) := by
  simp only [linked_parts]
  repeat first | apply Recordable.real | apply Recordable.atom | apply Recordable.bit |
    apply Recordable.every | apply Recordable.some | apply Recordable.imp | apply Recordable.both |
    apply Recordable.iff

theorem oldDrop (e : Inclusion V E) (π r D B : V.obj) :
    tableDrop E (e.j π) (e.j r) (e.j D) (e.j B) ↔ tableDrop V π r D B := by
  simp only [tableDrop,bitDrop,oldAll2,oldSome2,oldLiveBit,old_bit]

theorem Recordable.dropRule (V : ZFCModel.{0}) (π r D B : Nat) :
    Recordable V (fun s => tableDrop V (s π) (s r) (s D) (s B)) := by
  unfold tableDrop bitDrop
  repeat first | apply Recordable.atom | apply Recordable.bit | apply Recordable.liveBit |
    apply Recordable.every | apply Recordable.some | apply Recordable.imp | apply Recordable.both

end IU13B2.Dyadic.InternalTree.Loom
