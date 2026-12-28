import RelayInternalNumericProbe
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

def numericReader (M : Presentation O) (r : GraphReader V) (A : V.obj) :=
  ∃ π z a b, Grid V π ∧ V.mem z (C V) ∧ V.mem a (C V) ∧ V.mem b (C V) ∧
    ∀ x y, V.mem x (C V) → V.mem y (C V) → ∀ β : Prop,
      ((V.atPair A x y ↔ β) ↔ markedPossible M r π z a b x y β) ∧
      (pairReal V π a x y → ((V.atPair A x y ↔ β) ↔ (pairReal V π b x y ↔ β))) ∧
      (∀ l, readSide M (probes V r π z x y) l → (V.atPair A x y ↔ β) →
        possibleDiagram V l π z a b x y β)

theorem numeric_reader [Countable V.obj] (M : Presentation O) {r : GraphReader V}
    (a : readsGraph M r Q₀ R₀ p q τ) (h : groundReader M r A) : numericReader M r A := by
  obtain ⟨π,z,c,b,s,g,m,k,j,_,e⟩ := h
  refine ⟨π,z,c,b,g,m,k,j,?_⟩
  intro x y u v β
  obtain ⟨R,_,f⟩ := e β
  have t := ((f _ _ u v).1.symm.trans (f _ _ u v).2)
  refine ⟨t,?_,fun l d i => marked_numeric M r a g m u v β (t.mp i) d⟩
  intro w
  rw [t]
  exact ⟨fun s => (s.resolve_right (fun i => i.1 w)).2,fun i => .inl ⟨w,i⟩⟩

theorem numeric_refutation [Countable V.obj] (M : Presentation O) {r : GraphReader V}
    (a : readsGraph M r Q₀ R₀ p q τ) (h : groundReader M r A) :
    ∃ π z c b, Grid V π ∧ V.mem z (C V) ∧ V.mem c (C V) ∧ V.mem b (C V) ∧
      ∀ x y, V.mem x (C V) → V.mem y (C V) → ∀ β : Prop,
        ∀ l, readSide M (probes V r π z x y) l →
        (V.atPair A x y ↔ β) ∨
          ((¬ markedPossible M r π z c b x y β) ∧ possibleDiagram V l π z c b x y (¬ β)) := by
  obtain ⟨π,z,c,b,g,m,k,j,e⟩ := numeric_reader M a h
  refine ⟨π,z,c,b,g,m,k,j,?_⟩
  intro x y u v β l d
  by_cases w : V.atPair A x y ↔ β
  · exact .inl w
  have f : V.atPair A x y ↔ ¬ β := by tauto
  exact .inr ⟨fun i => w ((e _ _ u v β).1.mpr i),(e _ _ u v (¬ β)).2.2 _ d f⟩

end IU13B2.Dyadic.InternalTree.Loom
