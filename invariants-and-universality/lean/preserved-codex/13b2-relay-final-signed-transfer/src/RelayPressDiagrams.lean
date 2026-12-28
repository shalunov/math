import RelayPressQuantifiers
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

theorem oldEntry (e : Inclusion V E) (π r i j : V.obj) :
    sameEntry E (e.j π) (e.j r) (e.j i) (e.j j) ↔ sameEntry V π r i j := by
  simp only [sameEntry,←e.natural,oldAll1,old_bit]

theorem oldCongruent (e : Inclusion V E) (π r : V.obj) :
    congruentRows E (e.j π) (e.j r) ↔ congruentRows V π r := by
  simp only [congruentRows,←e.natural,oldAll2,oldAll1,old_bit,oldEntry]

theorem oldFounded (e : Inclusion V E) (π r : V.obj) :
    wellFoundedDiagram E (e.j π) (e.j r) → wellFoundedDiagram V π r := by
  intro k x u n
  have l : e.j x ≠ E.empty := fun h => n (e.inj _ _ (h.trans e.zero.symm))
  have b := k _ ((lift_real e _).mpr u) l
  simp only [oldSome1,oldAll1,old_bit] at b
  exact b

theorem oldDiagram (e : Inclusion V E) (π r : V.obj) :
    (E.mem (e.j r) (C E) ∧ congruentRows E (e.j π) (e.j r) ∧
      wellFoundedDiagram E (e.j π) (e.j r)) ↔
    (V.mem r (C V) ∧ congruentRows V π r ∧ wellFoundedDiagram V π r) := by
  refine ⟨fun w => ⟨(lift_real e _).mp w.1,(oldCongruent e _ _).mp w.2.1,
    oldFounded e _ _ w.2.2⟩,?_⟩
  rintro ⟨u,h,m⟩
  obtain ⟨_,_,_,b⟩ := readback_diagram m u h
  exact ⟨(b.up e).encoding,(b.up e).congruent,(b.up e).wellFounded⟩

theorem oldDownward (e : Inclusion V E) (π r D : V.obj) :
    downwardClosed E (e.j π) (e.j r) (e.j D) ↔ downwardClosed V π r D := by
  simp only [downwardClosed,lift_real,←e.natural,oldAll2,old_bit,oldEntry,e.mem]

end IU13B2.Dyadic.InternalTree.Loom
