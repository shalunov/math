import RelayProbeDefinition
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

def grounded (V : ZFCModel.{0}) (o c j k l P L π a b : V.obj) (s : Nat → V.obj) (x y : V.obj) (β : Prop) :=
  (sectionBits V o c j k l π a x y ∧ (sectionBits V o c j k l π b x y ↔ β)) ∨
    (¬sectionBits V o c j k l π a x y ∧ groundProbe V P L o s (probe_formula β).choose x y)

theorem dGrounded (V : ZFCModel.{0}) (o c j k l P L π a b x y : Nat) (r : Nat → Nat) (β : Prop) :
    V.D (fun s => grounded V (s o) (s c) (s j) (s k) (s l) (s P) (s L) (s π) (s a) (s b)
      (s ∘ r) (s x) (s y) β) := by
  have d (u : Nat) : V.D (fun s => sectionBits V (s o) (s c) (s j) (s k) (s l) (s π) (s u) (s x) (s y)) :=
    ⟨_,(section_fo o c j k l π u x y).choose_spec V⟩
  apply D.either
  · apply D.both (d a)
    by_cases t : β
    · simp only [t,iff_true]; exact d b
    simp only [t,iff_false]; exact (d b).neg
  exact (d a).neg.both (dGroundProbe V _ P L o x y r)

theorem marked_relation (V : ZFCModel.{0}) (P L π a b : V.obj) (s : Nat → V.obj) (β : Prop) :
    ∃ W, V.Rel (C V) (C V) W (fun x y => markedGround V P L π a b s x y β) := by
  let j := push V.omega (push (C V) (push V.empty (push V.one (push V.two
    (push P (push L (push π (push a (push b s)))))))))
  exact V.relate (C V) (C V) j (fun r => grounded V (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) (r 9)
    (r 10) (r 11) (fun n => r (n+12)) (r 0) (r 1) β)
    (dGrounded V 5 6 7 8 9 10 11 12 13 14 0 1 (fun n => n+15) β)

end IU13B2.Dyadic.InternalTree.Loom
