import RelayRangeColumn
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

theorem next_parts (V : ZFCModel.{0}) (π r D s T P L B c f : V.obj) :
    nextDiagram V π r D s T P L B c f ↔
      V.mem s (C V) ∧ congruentRows V π s ∧ downwardClosed V π s T ∧ V.mem P T ∧
      V.mem L T ∧ V.mem B V.omega ∧ codeOrder V π s P L ∧ diagramGeneric V π s T P L B ∧
      valueTable V π s T B c ∧ columnLink V π r D s T f ∧ tableDrop V π s T B := by
  constructor
  · intro h
    exact ⟨h.real,h.congruent,h.column,h.carrier,h.order,h.filter,h.laws,h.generic,h.values,
      h.link,h.descends⟩
  rintro ⟨m,n,o,p,q,r,t,u,v,w,x⟩
  exact ⟨m,n,o,p,q,r,t,u,v,w,x⟩

theorem oldNext (e : Inclusion V E) (π r D s T P L B c f : V.obj) :
    nextDiagram E (e.j π) (e.j r) (e.j D) (e.j s) (e.j T) (e.j P) (e.j L)
      (e.j B) (e.j c) (e.j f) ↔ nextDiagram V π r D s T P L B c f := by
  simp only [next_parts,lift_real,oldCongruent,oldDownward,←e.natural,e.mem,
    oldCodeOrder,oldDiagramGeneric,oldValueTable,oldLink,oldDrop]

theorem Recordable.nextTest (V : ZFCModel.{0}) (π r D t T P L B c f : Nat) :
    Recordable V (fun s => nextDiagram V (s π) (s r) (s D) (s t) (s T) (s P) (s L)
      (s B) (s c) (s f)) := by
  simp only [next_parts]
  repeat first | apply Recordable.real | apply Recordable.atom | apply Recordable.nat |
    apply Recordable.congruentRows | apply Recordable.downwardClosed | apply Recordable.codeOrder |
    apply Recordable.diagramGeneric | apply Recordable.valueTable | apply Recordable.link |
    apply Recordable.dropRule | apply Recordable.both

theorem liftable.nextTest (r D t T P L B c f : Nat) :
    liftable (fun V _ π s => nextDiagram V π (s r) (s D) (s t) (s T) (s P) (s L)
      (s B) (s c) (s f)) := by
  apply liftable.localTest
  · exact fun V => Recordable.nextTest V 1 (r+2) (D+2) (t+2) (T+2) (P+2)
      (L+2) (B+2) (c+2) (f+2)
  exact fun _ _ e _ _ _ _ _ => oldNext e _ _ _ _ _ _ _ _ _ _

end IU13B2.Dyadic.InternalTree.Loom
