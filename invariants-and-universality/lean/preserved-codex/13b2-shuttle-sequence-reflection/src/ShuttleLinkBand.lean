import ShuttleBand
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

variable {K₀ J₀ : V.obj} {t' Y' : E.obj}

structure NetworkPins (V : ZFCModel.{0}) (U A f i Z X R K₀ J₀ : V.obj) : Prop where
  band : Band V U A f i
  count : Count V X
  all : Items V U A X
  rel : V.Rel X X R (PinWire V U A f i V.empty V.one V.two V.omega)
  yes : ∀ p, V.mem p K₀ ↔ V.mem p X ∧ ∃ x, Pins V U i V.one p x ∧ V.mem x Z
  no : ∀ p, V.mem p J₀ ↔ V.mem p X ∧ ∃ x, Pins V U i V.one p x ∧ ¬ V.mem x Z

theorem Band.network (b : Band V U A f i) (Z : V.obj) :
    ∃ X R K₀ J₀, NetworkPins V U A f i Z X R K₀ J₀ := by
  obtain ⟨X,h,q⟩ := b.items
  obtain ⟨R,r⟩ := V.relate X X (push U (push A (push f (push i (push V.empty (push V.one
    (push V.two (V.env V.omega))))))))
    (fun s => PinWire V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 0) (s 1))
    (by unfold PinWire; int16410)
  obtain ⟨K,y⟩ := V.cut X (push U (push i (push V.one (V.env Z)))) (fun s =>
    ∃ x, Pins V (s 1) (s 2) (s 3) (s 0) x ∧ V.mem x (s 4)) (by unfold Pins; int16410)
  obtain ⟨J,n⟩ := V.cut X (push U (push i (push V.one (V.env Z)))) (fun s =>
    ∃ x, Pins V (s 1) (s 2) (s 3) (s 0) x ∧ ¬ V.mem x (s 4)) (by unfold Pins; int16410)
  exact ⟨X,R,K,J,b,h,q,r,y,n⟩

theorem Items.input (a : Items V U A X) (h : V.mem n V.omega) : V.mem (port V n) X :=
  (a _).mpr (.inl ⟨_,h,rfl⟩)
theorem Items.flip (a : Items V U A X) (h : V.mem n V.omega) : V.mem (invert V n) X :=
  (a _).mpr (.inr (.inl ⟨_,h,rfl⟩))
theorem Items.cell (a : Items V U A X) (u : V.mem x U) (h : V.mem j A) : V.mem (mask V x j) X :=
  (a _).mpr (.inr (.inr ⟨_,_,u,h,rfl⟩))

end IU13B2.Dyadic.InternalTree.Loom
