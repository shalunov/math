import RelayPressSyntax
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

theorem codeOrder_parts (V : ZFCModel.{0}) (π r P L : V.obj) :
    codeOrder V π r P L ↔
      (∀ i, V.mem i V.omega → Bit V π r i P → diagramEdge V π r L i i) ∧
      (∀ i j k, V.mem i V.omega → V.mem j V.omega → V.mem k V.omega →
    Bit V π r i P → Bit V π r j P → Bit V π r k P → diagramEdge V π r L i j →
    diagramEdge V π r L j k → diagramEdge V π r L i k) := by
  constructor <;> rintro ⟨x0,x1⟩ <;> exact ⟨x0,x1⟩

theorem oldCodeOrder (e : Inclusion V E) (π r P L : V.obj) :
    codeOrder E (e.j π) (e.j r) (e.j P) (e.j L) ↔
      codeOrder V π r P L := by
  simp only [codeOrder_parts,←e.natural,oldAll1,oldAll3,old_bit,oldDiagramEdge]

theorem diagramGeneric_parts (V : ZFCModel.{0}) (π r U P L B : V.obj) :
    diagramGeneric V π r U P L B ↔
      (∀ i, V.mem i V.omega → Bit V π r i B → V.mem i U ∧ Bit V π r i P) ∧
      (∃ i, V.mem i V.omega ∧ Bit V π r i B) ∧
      (∀ i j, V.mem i V.omega → V.mem j U → Bit V π r i B →
    Bit V π r j P → diagramEdge V π r L i j → Bit V π r j B) ∧
      (∀ i j, V.mem i V.omega → V.mem j V.omega → Bit V π r i B → Bit V π r j B →
    ∃ k, V.mem k V.omega ∧ Bit V π r k B ∧ diagramEdge V π r L k i ∧ diagramEdge V π r L k j) ∧
      (∀ D, V.mem D U → diagramDense V π r P L D →
    ∃ i, V.mem i V.omega ∧ Bit V π r i B ∧ Bit V π r i D) := by
  constructor <;> rintro ⟨x0,x1,x2,x3,x4⟩ <;> exact ⟨x0,x1,x2,x3,x4⟩

theorem oldDiagramGeneric (e : Inclusion V E) (π r U P L B : V.obj) :
    diagramGeneric E (e.j π) (e.j r) (e.j U) (e.j P) (e.j L) (e.j B) ↔
      diagramGeneric V π r U P L B := by
  simp only [diagramGeneric_parts,←e.natural,oldAll1,oldAll2,oldSome1,old_bit,e.mem,oldDiagramEdge,oldDiagramDense]

end IU13B2.Dyadic.InternalTree.Loom
