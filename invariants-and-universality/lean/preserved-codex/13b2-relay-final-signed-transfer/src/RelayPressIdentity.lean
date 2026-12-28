import RelayPressBoth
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

def fixedSigns (V : ZFCModel.{0}) (A : V.obj) (l : List Formula) :=
  ∃ d z a b, Grid V d ∧ V.mem z (C V) ∧ V.mem a (C V) ∧ V.mem b (C V) ∧
    exactDiagrams V A l d z a b

def fitting (V : ZFCModel.{0}) (D R i : V.obj) :=
  ∃ t, rowOf V D i t ∧ V.atPair R i t

theorem fitting_set (V : ZFCModel.{0}) (D R : V.obj) :
    ∃ S, ∀ i, V.mem i S ↔ V.mem i V.omegaTwo ∧ V.Cofinality V.omegaOne i ∧ fitting V D R i := by
  obtain ⟨S,h⟩ := V.cut V.omegaTwo (push V.omegaOne (push D (V.env R)))
    (fun s => V.Cofinality (s 1) (s 0) ∧ fitting V (s 2) (s 3) (s 0)) (by
      apply ZFCModel.D.both
      · exact ⟨_,(cofinal_form 1 0).choose_spec V⟩
      unfold fitting rowOf
      int16410)
  exact ⟨S,h⟩

variable {sys : System V P L T D₀ φ ψ}
    {M₁ : Presentation (internalOrder sys.iter.orderOn)} {g₁ : Generic (internalOrder sys.iter.orderOn) G}
    {D₁ : (extension M₁ g₁).obj}

theorem ActualRows.frozen_signs (t : ActualRows sys M₁ g₁ R Y D₁) (hc : CH V)
    {π A X z : (extension M₁ g₁).obj} (d : Grid (extension M₁ g₁) π)
    (u : Bank13B2.unbounded (extension M₁ g₁) X)
    (v : (extension M₁ g₁).sub X (extension M₁ g₁).omegaTwo)
    (w : ∀ i, (extension M₁ g₁).mem i X → representsAt (extension M₁ g₁) A D₁ π l i z) :
    fixedSigns (extension M₁ g₁) A l := by
  obtain ⟨_,h,_⟩ := u _ (extension M₁ g₁).laws.omegaTwo_spec.2.1
  obtain ⟨_,f,a,b,c,_,k,_⟩ := w _ h
  refine ⟨f,a,b,c,k.1,k.2.1,k.2.2.1,k.2.2.2.1,t.conclude hc u v ?_⟩
  intro i j
  obtain ⟨B,_,_,_,_,b,p,g⟩ := w _ j
  obtain ⟨rfl,rfl,rfl,rfl⟩ := k.unique d p
  rwa [map_at t.rows.graph b]

end IU13B2.Dyadic.InternalTree.Loom
