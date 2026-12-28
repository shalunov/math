import RelayReachParameters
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

abbrev realPredicate := (K : ZFCModel.{0}) → K.obj → K.obj → (Nat → K.obj) → Prop

def parameters (P : realPredicate) (V : ZFCModel.{0}) (s : Nat → V.obj) :=
  P V (s 0) (s 1) (fun j => s (j+2))

structure inRow (V : ZFCModel.{0}) (F π A i : V.obj)
    (K : ZFCModel.{0}) (e : Inclusion K V) (B d : K.obj) : Prop where
  reals : V.app F i = e.j (C K)
  base : ∃ b, Grid K b ∧ e.j b = π
  graph : ∀ x y, K.mem x (C K) → K.mem y (C K) →
    (K.atPair B x y ↔ V.atPair A (e.j x) (e.j y))
  chart : Grid K d

def transfer (P : realPredicate) (V : ZFCModel.{0}) (F π A i : V.obj) :=
  earlierRows V F i → ∀ (K : ZFCModel.{0}) (e : Inclusion K V) (B d : K.obj),
    inRow V F π A i K e B d → ∀ s : Nat → K.obj, (∀ j, K.mem (s j) (C K)) →
      (P V A (e.j d) (e.j ∘ s) ↔ P K B d s)

structure liftable (P : realPredicate) : Prop where
  definable : ∀ V, Recordable V (parameters P V)
  reflects : ∀ V F π A, risingRows V F → Grid V π → closedOften V (transfer P V F π A)

variable {P Q : realPredicate}

theorem liftable.localTest (r : ∀ V, Recordable V (parameters P V))
    (u : ∀ (K V : ZFCModel.{0}) (e : Inclusion K V) (A : V.obj) (B d : K.obj),
      Grid K d → ∀ s : Nat → K.obj, P V A (e.j d) (e.j ∘ s) ↔ P K B d s) :
    liftable P := by
  refine ⟨r,fun V F π A _ _ => closedOften.constant ?_⟩
  exact fun _ _ _ K e B d m s _ => u K V e A B d m.chart s

theorem liftable.congr (h : liftable P)
    (a : ∀ V A d s, P V A d s ↔ Q V A d s) : liftable Q := by
  refine ⟨fun V => (h.definable V).congr (fun _ => a V _ _ _),?_⟩
  intro V F π A r g
  apply (h.reflects V F π A r g).weaken
  intro i _ m y K e B d t s p
  exact (a _ _ _ _).symm.trans ((m y _ _ _ _ t s p).trans (a _ _ _ _))

theorem liftable.imp (h : liftable P) (k : liftable Q) :
    liftable (fun V A d s => P V A d s → Q V A d s) := by
  refine ⟨fun V => (h.definable V).imp (k.definable V),?_⟩
  intro V F π A r g
  apply ((h.reflects V F π A r g).combine (k.reflects V F π A r g)).weaken
  intro i _ m y K e B d t s p
  exact imp_congr (m.1 y _ _ _ _ t s p) (m.2 y _ _ _ _ t s p)

theorem liftable.bot : liftable (fun _ _ _ _ => False) :=
  localTest Recordable.bot (fun _ _ _ _ _ _ _ _ => Iff.rfl)

theorem liftable.neg (h : liftable P) : liftable (fun V A d s => ¬ P V A d s) :=
  h.imp liftable.bot

theorem liftable.both (h : liftable P) (k : liftable Q) :
    liftable (fun V A d s => P V A d s ∧ Q V A d s) := by
  apply (h.imp k.neg).neg.congr
  intro V A d s
  tauto

theorem liftable.either (h : liftable P) (k : liftable Q) :
    liftable (fun V A d s => P V A d s ∨ Q V A d s) := by
  apply (h.neg.imp k).congr
  intro V A d s
  tauto

theorem liftable.iff (h : liftable P) (k : liftable Q) :
    liftable (fun V A d s => P V A d s ↔ Q V A d s) := by
  apply ((h.imp k).both (k.imp h)).congr
  intro V A d s
  tauto

end IU13B2.Dyadic.InternalTree.Loom
