import RelayChartSplit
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

def realMatrix (V : ZFCModel.{0}) (P : (Nat → V.obj) → Prop) :=
  ∃ W : (Nat → V.obj) → V.obj → V.obj → Prop,
    (∀ F : Nat → V.obj, (∀ i, BorelMap V (F i)) →
      ∀ f g, BorelMap V f → BorelMap V g →
        Event V (fun t => W (valuesAt V F t) (V.app f t) (V.app g t))) ∧
    ∀ s, P s ↔ ∃ u, V.mem u (C V) ∧ ∀ v, V.mem v (C V) → W s u v

theorem tack_borel {n : Nat} {F : Nat → V.obj} {K : Fin n → V.obj}
    (p : ∀ i, BorelMap V (F i)) (q : ∀ i, BorelMap V (K i)) (i : Nat) :
    BorelMap V (tack F K i) := by
  unfold tack
  split
  · exact q _
  exact p _

theorem tack_back {α : Type} {n : Nat} (s : Nat → α) (u : Fin n → α) :
    tack s u ∘ (fun i => i+n) = s := by
  funext i
  simp [Function.comp,tack]

theorem tack_front {α : Type} {n : Nat} (s : Nat → α) (u : Fin n → α) :
    tack s u ∘ (fun i : Fin n => i.val) = u := by
  funext i
  simp [Function.comp,tack]

theorem tack_chart {n : Nat} {K : Fin n → V.obj} {F : Nat → V.obj}
    (h : ontoChart V K) (p : ∀ i, BorelMap V (F i)) (m : BorelMap V f) :
    ∃ Z : Nat → V.obj, (∀ i, BorelMap V (Z i)) ∧
      ∀ t, V.mem t (C V) → valuesAt V Z t =
        tack (valuesAt V F t) (fun i => V.app (K i) (V.app f t)) := by
  choose J j k using fun i => compose m (h.1 i)
  refine ⟨_,tack_borel p j,?_⟩
  intro t b
  change (fun a => V.app a t) ∘ tack F J = _
  rw [tack_map]
  have e : (fun a => V.app a t) ∘ J = fun i => V.app (K i) (V.app f t) :=
    funext fun i => k i _ b
  rw [e]
  rfl

end IU13B2.Dyadic.InternalTree.Loom
