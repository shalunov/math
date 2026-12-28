import RelayPressValues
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

theorem oldNumberTable (e : Inclusion V E) (π r H : V.obj) :
    numberTable E (e.j π) (e.j r) (e.j H) ↔
      numberTable V π r H := by
  simp only [numberTable,←e.natural,lift_real,oldAll2,oldAll1,oldSome1,old_bit]

theorem oldAllNumbers (e : Inclusion V E) (π r H : V.obj) :
    allNumbers E (e.j π) (e.j r) (e.j H) ↔
      allNumbers V π r H := by
  simp only [allNumbers,←e.natural,oldNumberTable,oldAll1,oldSome1,old_bit]

theorem oldNamesSubset (e : Inclusion V E) (π r H j x : V.obj) :
    namesSubset E (e.j π) (e.j r) (e.j H) (e.j j) (e.j x) ↔
      namesSubset V π r H j x := by
  simp only [namesSubset,←e.natural,oldAll1,oldSome1,old_bit]

theorem oldGridLine (e : Inclusion V E) (π r H t i j k : V.obj) :
    gridLine E (e.j π) (e.j r) (e.j H) (e.j t) (e.j i) (e.j j) (e.j k) ↔
      gridLine V π r H t i j k := by
  simp only [gridLine,←e.natural,oldSome4,old_bit,oldDiagramPair]

theorem oldGridMatch (e : Inclusion V E) (π r H p : V.obj) :
    gridMatch E (e.j π) (e.j r) (e.j H) (e.j p) ↔
      gridMatch V π r H p := by
  simp only [gridMatch,←e.natural,oldAll1,oldAll3,oldSome1,oldSome3,old_bit,old_address,oldGridLine]

end IU13B2.Dyadic.InternalTree.Loom
