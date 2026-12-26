import AlgebraAPI1645
import ReflectionUltra
import Mathlib.GroupTheory.Commutator.Basic
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU1632
open scoped Classical commutatorElement
universe u
variable {B I X : Type u} [CompleteBooleanAlgebra B] {a : Cardinal.{u}}

structure SectionMap [Group X] (U : Ultra B) (G : GroupName B a) (f : Val B a → X) : Prop where
  unit : f G.unit = 1
  eq : ∀ x y, G.has ⊤ x → G.has ⊤ y → (U.holds (x.agree y) ↔ f x = f y)
  mul : ∀ x y, G.has ⊤ x → G.has ⊤ y → f (G.mul x y) = f x * f y

def GroundTwo (X : Type u) [Group X] : Prop :=
  ∀ x y z : X, ⁅x,y⁆ * z = z * ⁅x,y⁆

def GroundLaw (L : Law) (X : Type u) [Group X] : Prop :=
  match L with
  | .two => GroundTwo X
  | .exponent n _ => GroundTwo X ∧ ∀ x : X, x ^ n = 1
  | .derived n _ => GroundTwo X ∧ ∀ x : X, x ∈ commutator X → x ^ n = 1
  | .small b => (∀ x y : X, x ∈ commutator X → y ∈ commutator X →
      x = 1 ∨ y = 1 ∨ x = y) ∧ (b = true → ∀ x : X, x ^ 4 = 1)

structure GroupAmbient (B : Type u) [CompleteBooleanAlgebra B] (a : Cardinal.{u}) (L : Law) where
  X : Type u
  [group : Group X]
  law : GroundLaw L X
  fits : ∀ G : GroupName B a, L.holds ⊤ G → ∀ U : Ultra B,
    ∃ f : Val B a → X, SectionMap U G f

structure TensorAmbient (B I : Type u) [CompleteBooleanAlgebra B] (a : Cardinal.{u}) where
  X : Type u
  [group : CommGroup X]
  op : (I → X) → X
  add : ∀ x i y, op (Function.update x i (x i * y)) = op x * op (Function.update x i y)
  fits : ∀ T : TensorName B I a, T.Laws ⊤ → ∀ U : Ultra B,
    ∃ (f : I → Val B a → X) (g : Val B a → X),
      (∀ i, SectionMap U (T.input i) (f i)) ∧ SectionMap U T.output g ∧
      ∀ x, T.typed ⊤ x → g (T.op x) = op fun i => f i (x i)
attribute [instance] GroupAmbient.group TensorAmbient.group
end IU1645
end
