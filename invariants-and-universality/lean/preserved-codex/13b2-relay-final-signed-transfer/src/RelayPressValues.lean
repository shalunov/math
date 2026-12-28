import RelayPressOrder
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

theorem valueTable_parts (V : ZFCModel.{0}) (π r D B c : V.obj) :
    valueTable V π r D B c ↔
      (V.mem c (C V)) ∧
      (∀ i, V.mem i D → ∃ j, V.mem j V.omega ∧ Bit V π c i j) ∧
      (∀ j, V.mem j V.omega → ∃ i, V.mem i D ∧ Bit V π c i j) ∧
      (∀ i i' j j', V.mem i D → V.mem i' D → V.mem j V.omega → V.mem j' V.omega →
    sameEntry V π r i i' → Bit V π c i j → Bit V π c i' j' → sameEntry V π r j j') ∧
      (∀ i j, V.mem i D → V.mem j V.omega → Bit V π c i j →
    ∀ k, V.mem k V.omega →
      (Bit V π r k j ↔ ∃ u, V.mem u D ∧ liveBit V π r B i u ∧ Bit V π c u k)) := by
  constructor <;> rintro ⟨x0,x1,x2,x3,x4⟩ <;> exact ⟨x0,x1,x2,x3,x4⟩

theorem oldValueTable (e : Inclusion V E) (π r D B c : V.obj) :
    valueTable E (e.j π) (e.j r) (e.j D) (e.j B) (e.j c) ↔
      valueTable V π r D B c := by
  simp only [valueTable_parts,←e.natural,oldAll1,oldAll2,oldAll4,oldSome1,old_bit,oldEntry,lift_real,oldLiveBit]

theorem forcingDiagram_parts (V : ZFCModel.{0}) (π r D P L B c : V.obj) :
    forcingDiagram V π r D P L B c ↔
      ((V.mem r (C V)) ∧
      (congruentRows V π r) ∧
      (wellFoundedDiagram V π r)) ∧
      (downwardClosed V π r D) ∧
      (V.mem P D) ∧
      (V.mem L D) ∧
      (V.mem B V.omega) ∧
      (codeOrder V π r P L) ∧
      (diagramGeneric V π r D P L B) ∧
      (valueTable V π r D B c) := by
  constructor
  · rintro ⟨a,b,c,d,f,g,h,i,j,k⟩
    exact ⟨⟨a,b,c⟩,d,f,g,h,i,j,k⟩
  rintro ⟨⟨a,b,c⟩,d,f,g,h,i,j,k⟩
  exact ⟨a,b,c,d,f,g,h,i,j,k⟩

theorem oldForcingDiagram (e : Inclusion V E) (π r D P L B c : V.obj) :
    forcingDiagram E (e.j π) (e.j r) (e.j D) (e.j P) (e.j L) (e.j B) (e.j c) ↔
      forcingDiagram V π r D P L B c := by
  simp only [forcingDiagram_parts,←e.natural,oldDiagram,oldDownward,oldCodeOrder,oldDiagramGeneric,oldValueTable,e.mem]

end IU13B2.Dyadic.InternalTree.Loom
