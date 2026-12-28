import RelayPressPack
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

open IU13B1.Reflection

variable {J J' : (Nat → V.obj) → Prop}

theorem Recordable.env (h : V.D J) : Recordable V (fun s => J (probesEnv V s)) :=
  ⟨h.choose,fun _ => h.choose_spec _⟩

theorem Recordable.grid (V : ZFCModel.{0}) (π : Nat) :
    Recordable V (fun s => Grid V (s π)) := by
  unfold Grid
  apply Recordable.some
  exact (Recordable.env (D.product V 0 0 5)).both (Recordable.env (D.injection V (π+1+5) 5 0))

theorem record_address (V : ZFCModel.{0}) (π i j k : Nat) :
    V.D (fun s => Address V (s π) (s i) (s j) (s k)) := by
  unfold Address
  int16410

theorem Recordable.join (V : ZFCModel.{0}) (π x y t : Nat) :
    Recordable V (fun s => JoinBits V (s π) (s x) (s y) (s t)) := by
  unfold JoinBits
  apply Recordable.every
  apply Recordable.iff (Recordable.atom V 0 (t+1))
  apply Recordable.either
  · apply Recordable.some
    exact (Recordable.atom V 0 (x+2)).both (Recordable.env (record_address V (π+2+5) 2 5 6))
  apply Recordable.some
  exact (Recordable.atom V 0 (y+2)).both (Recordable.env (record_address V (π+2+5) 3 5 6))

theorem Recordable.gridBits (V : ZFCModel.{0}) (π d t : Nat) :
    Recordable V (fun s => gridBits V (s π) (s d) (s t)) := by
  unfold Loom.gridBits
  repeat first | apply Recordable.nat | apply Recordable.bit | apply Recordable.address | apply Recordable.every | apply Recordable.imp | apply Recordable.iff

theorem Recordable.packedTests (V : ZFCModel.{0}) (π d z a b t : Nat) :
    Recordable V (fun s => packedTests V (s π) (s d) (s z) (s a) (s b) (s t)) := by
  unfold Loom.packedTests
  repeat first | apply Recordable.grid | apply Recordable.real | apply Recordable.gridBits | apply Recordable.join | apply Recordable.some | apply Recordable.both

end IU13B2.Dyadic.InternalTree.Loom
