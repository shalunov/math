import RelayReachClosed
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

def earlierRows (V : ZFCModel.{0}) (F a : V.obj) :=
  (∃ i, V.mem i a) ∧ ∀ x, V.mem x (V.app F a) → ∃ b, V.mem b a ∧ V.mem x (V.app F b)

theorem earlierRows.tuple (h : earlierRows V F a) (j : V.mem a V.omegaTwo)
    (w : risingRows V F) {n : Nat} (v : Fin n → V.obj) (b : ∀ i, V.mem (v i) (V.app F a)) :
    ∃ i, V.mem i a ∧ ∀ k, V.mem (v k) (V.app F i) := by
  induction n with
  | zero =>
    obtain ⟨i,m⟩ := h.1
    exact ⟨_,m,fun k => Fin.elim0 k⟩
  | succ n ih =>
    obtain ⟨i,m,t⟩ := ih (fun k => v k.succ) (fun _ => b _)
    obtain ⟨l,k,u⟩ := h.2 _ (b 0)
    have o := V.laws.omegaTwo_spec.1.1
    have p := o.1 _ j _ m
    have q := o.1 _ j _ k
    rcases o.2.2 _ _ p q with rfl|e|e
    · refine ⟨_,m,?_⟩
      intro s
      cases s using Fin.cases with
      | zero => exact u
      | succ s => exact t s
    · refine ⟨_,k,?_⟩
      intro s
      cases s using Fin.cases with
      | zero => exact u
      | succ s => exact w.mono _ _ q e _ (t s)
    refine ⟨_,m,?_⟩
    intro s
    cases s using Fin.cases with
    | zero => exact w.mono _ _ p e _ u
    | succ s => exact t s

theorem record_support (V : ZFCModel.{0}) (φ : Formula) :
    ∃ n : Nat, ∀ s t : Nat → V.obj, (∀ i, i < n → s i = t i) →
      (φ.holds V.mem s ↔ φ.holds V.mem t) := by
  induction φ with
  | bot => exact ⟨0,fun _ _ _ => Iff.rfl⟩
  | eq i j =>
    refine ⟨i+j+1,fun s t h => ?_⟩
    change (s i = s j ↔ t i = t j)
    rw [h i (by omega),h j (by omega)]
  | mem i j =>
    refine ⟨i+j+1,fun s t h => ?_⟩
    change (V.mem (s i) (s j) ↔ V.mem (t i) (t j))
    rw [h i (by omega),h j (by omega)]
  | imp p q x y =>
    obtain ⟨i,u⟩ := x
    obtain ⟨j,v⟩ := y
    exact ⟨i+j,fun s t h => imp_congr (u s t (fun k l => h _ (by omega)))
      (v s t (fun k l => h _ (by omega)))⟩
  | all p x =>
    obtain ⟨i,u⟩ := x
    refine ⟨i,fun s t h => forall_congr' (fun z => u (push z s) (push z t) ?_)⟩
    intro j m
    cases j with
    | zero => rfl
    | succ j => exact h _ (by omega)

end IU13B2.Dyadic.InternalTree.Loom
