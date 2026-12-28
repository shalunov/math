import RelayPressTransfer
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

def localConflict (M : Presentation O) (r : GraphReader V) (A : V.obj)
    (l : List Formula) (π z a : V.obj) :=
  ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧ ¬ pairReal V π a x y ∧
    ∃ β : Prop, ¬ (V.atPair A x y ↔ β) ∧
      (V.atPair A x y ↔ ¬ β) ∧ ¬ codedPossible M r π z x y β ∧
      codedPossible M r π z x y (¬ β) ∧
      numericProbe V l π z x y β ∧ sectionProbe V l π z x y β ∧
      numericProbe V l π z x y (¬ β) ∧ sectionProbe V l π z x y (¬ β) ∧
      ∀ j, readSide M (probes V r π z x y) j → numericProbe V j π z x y (¬ β)

def testsAt (M : Presentation O) (r : GraphReader V) (π z : V.obj) (l : List Formula) :=
  ∀ x y, V.mem x (C V) → V.mem y (C V) → readSide M (probes V r π z x y) l

def splitReader (M : Presentation O) (r : GraphReader V) (A : V.obj) (l : List Formula) :=
  ∃ π z a b, Grid V π ∧ V.mem z (C V) ∧ V.mem a (C V) ∧ V.mem b (C V) ∧
    (∀ x y, V.mem x (C V) → V.mem y (C V) → ∀ β : Prop,
      ((V.atPair A x y ↔ β) ↔ markedPossible M r π z a b x y β)) ∧
    (testsAt M r π z l → localConflict M r A l π z a)

theorem numericReader.split {r : GraphReader V} (h : numericReader M r A) (u : ¬fixedSigns V A l) :
    splitReader M r A l := by
  obtain ⟨π,z,a,b,d,m,c,k,f⟩ := h
  refine ⟨π,z,a,b,d,m,c,k,fun _ _ i j β => (f _ _ i j β).1,?_⟩
  intro v
  by_contra n
  apply u
  refine ⟨π,z,a,b,d,m,c,k,?_⟩
  intro x y i j β
  have t := v _ _ i j
  have s := f _ _ i j β
  refine ⟨s.2.2 _ t,?_⟩
  rintro (⟨e,o⟩|⟨e,o⟩)
  · exact (s.2.1 e).mpr o
  by_contra w
  have w' : V.atPair A x y ↔ ¬ β := by tauto
  have h' := f _ _ i j (¬ β)
  have p : ¬codedPossible M r π z x y β := fun l => w (s.1.mpr (.inr ⟨e,l⟩))
  have q := ((h'.1.mp w').resolve_left (fun z => e z.1)).2
  have a' (l) (r' : readSide M (probes V r π z x y) l) :=
    ((h'.2.2 l r' w').resolve_left (fun z => e z.1)).2
  exact n ⟨x,y,i,j,e,β,w,w',p,q,o,(exact_numeric_probe l d m i j β).mp o,
    a' _ t,(exact_numeric_probe l d m i j (¬ β)).mp (a' _ t),a'⟩

end IU13B2.Dyadic.InternalTree.Loom
