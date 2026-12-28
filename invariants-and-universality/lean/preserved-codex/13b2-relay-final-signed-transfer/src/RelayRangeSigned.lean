import RelayRangeWhole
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

def limitedSign (V : ZFCModel.{0}) (π z a b c d : V.obj) (e : Plate V) (n : V.obj)
    (mode : Prop) (x y : V.obj) (β : Prop) :=
  (pairReal V π a x y ∧ (pairReal V π b x y ↔ β)) ∨
    (¬pairReal V π a x y ∧
      ((pairReal V π c x y ∧ (pairReal V π d x y ↔ β)) ∨
        (¬pairReal V π c x y ∧ limitedDigits V (certifiedProbe mode β) (testedLaws [])
          pulseQueries e n π z x y β)))

theorem limitedSign_iff {a : Plate V} (m : V.mem a.D (C V)) (π z b c d e n : V.obj)
    (mode : Prop) (x y : V.obj) (β : Prop) :
    limitedSign V π z b c d e a n mode x y β ↔ mountedSign V π z b c d e a n mode x y β := by
  unfold limitedSign mountedSign
  rw [limited_iff m]

theorem liftable.signed (mode β : Prop)
    (z a b c d r D p l n x y : Nat) (ι : Fin 24 → Nat) :
    liftable (fun V _ π s => limitedSign V π (s z) (s a) (s b) (s c) (s d)
      (plateAt V s r D p l ι) (s n) mode (s x) (s y) β) := by
  have A := liftable.pair a x y
  have B := liftable.pair b x y
  have H := liftable.pair c x y
  have L := liftable.pair d x y
  have test := liftable.test r D p l ι n z x y (certifiedProbe mode β) (testedLaws []) pulseQueries β
  exact (A.both (B.iff (liftable.fixed β))).either
    (A.neg.both ((H.both (L.iff (liftable.fixed β))).either (H.neg.both test)))

def classifies (mode β : Prop) : realPredicate :=
  fun V A π s => ∀ x, V.mem x (C V) → ∀ y, V.mem y (C V) →
    ((V.atPair A x y ↔ β) ↔ limitedSign V π (s 0) (s 1) (s 2) (s 3) (s 4)
      (plateAt V s 5 6 7 8 (fun i => i.val+10)) (s 9) mode x y β)

theorem classifies.lift (mode β : Prop) : liftable (classifies mode β) := by
  unfold classifies
  apply liftable.allReal
  apply liftable.allReal
  exact ((liftable.graph 1 0).iff (liftable.fixed β)).iff
    (liftable.signed mode β 2 3 4 5 6 7 8 9 10 11 1 0 (fun i => i.val+12))

theorem classifies.all (V : ZFCModel.{0}) (F π A : V.obj) (h : risingRows V F) (g : Grid V π) :
    closedOften V (fun i => ∀ mode β, transfer (classifies mode β) V F π A i) := by
  have w := fun a b => (classifies.lift a b).reflects V F π A h g
  apply (((w True True).combine (w True False)).combine
    ((w False True).combine (w False False))).weaken
  intro i _ t mode β
  by_cases u : mode <;> by_cases v : β
  · rw [propext (iff_true_intro u),propext (iff_true_intro v)]
    exact t.1.1
  · rw [propext (iff_true_intro u),propext (iff_false_intro v)]
    exact t.1.2
  · rw [propext (iff_false_intro u),propext (iff_true_intro v)]
    exact t.2.1
  rw [propext (iff_false_intro u),propext (iff_false_intro v)]
  exact t.2.2

end IU13B2.Dyadic.InternalTree.Loom
