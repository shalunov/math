import IU13BCausalHistory

namespace IU13B1.Causal
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}
variable {δ : Rule}
variable {o : V.obj}

theorem valueF (v F q : Nat) : Uniform (fun V s => s v = interpret V (s F) (s q)) := by
  obtain ⟨φ,g⟩ := Sparse.code_value
  let r := push v (push F (fun _ => q))
  exact ⟨IU11121.Extension.rename r φ,fun V s => (renamed V.mem s r φ).trans (g V _)⟩

def Tests (V : ZFCModel.{0}) (o X H u v : V.obj) :=
  ∃ c x y, (∀ z, V.mem z c ↔ V.sub z o) ∧ x = interpret V X u ∧ y = interpret V H v ∧
    StepBelow V o c x y

def Slot (V : ZFCModel.{0}) (F o k H v : V.obj) :=
  ∃ X, Initial V F k X ∧ ∃ r u, V.mem r F ∧ V.atPair r k u ∧
    (∀ l, support V r l → V.mem l k ∨ l = k) ∧ Tests V o X H u v

theorem testsF (o X H u v : Nat) :
    Uniform (fun V s => Tests V (s o) (s X) (s H) (s u) (s v)) := by
  unfold Tests
  apply exF
  apply exF
  apply exF
  apply con
  · packetFO
  apply con
  · apply valueF
  apply con
  · apply valueF
  apply SyntaxAll.stepF

theorem slotF (F o k H v : Nat) :
    Uniform (fun V s => Slot V (s F) (s o) (s k) (s H) (s v)) := by
  unfold Slot support
  repeat first | apply testsF | apply initialF | apply memF | apply eqF | apply SyntaxAll.entryF
               | apply con | apply dis | apply toF | apply allF | apply exF

theorem tests_iff : Tests V o X H u v ↔
    StepBelow V o (V.power o) (interpret V X u) (interpret V H v) := by
  constructor
  · rintro ⟨c,_,_,w,rfl,rfl,b⟩
    have e := V.laws.ext c (V.power o) (fun z => (w z).trans (V.laws.power_spec _ _).symm)
    rwa [e] at b
  exact fun b => ⟨_,_,_,fun _ => V.laws.power_spec _ _,rfl,rfl,b⟩

end IU13B1.Causal
