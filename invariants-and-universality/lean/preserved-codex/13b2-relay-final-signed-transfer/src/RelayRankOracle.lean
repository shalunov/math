import RelayRankStep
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

def overTuple (V : ZFCModel.{0}) (t : V.obj) : Formula → Prop
  | .eq i j => ∃ x, Fragment.At V t i x ∧ Fragment.At V t j x
  | .mem i j => ∃ x y, Fragment.At V t i x ∧ Fragment.At V t j y ∧ V.mem x y
  | .bot => False
  | .imp p q => overTuple V t p → overTuple V t q
  | .all p => ∀ x r, r = V.ordered x t → overTuple V r p

theorem over_tuple_def (V : ZFCModel.{0}) (φ : Formula) (t : Nat) :
    V.D (fun s => overTuple V (s t) φ) := by
  induction φ generalizing t with
  | eq i j =>
    simp only [overTuple]
    apply D.some
    exact (at_def V i (t+1) 0).both (at_def V j (t+1) 0)
  | mem i j =>
    simp only [overTuple]
    apply D.some
    apply D.some
    exact (at_def V i (t+2) 1).both ((at_def V j (t+2) 0).both (D.atom V 1 0))
  | bot => exact ⟨.bot,fun _ => Iff.rfl⟩
  | imp p q h k => exact (h t).imp (k t)
  | all p h =>
    simp only [overTuple]
    apply D.every
    apply D.every
    exact (D.orderedEq V 0 1 (t+2)).imp (h 0)

theorem over_tuple {s : Nat → V.obj} (φ : Formula) (w : Binds V (width φ) t s) :
    overTuple V t φ ↔ φ.holds V.mem s := by
  induction φ generalizing t s with
  | eq i j | mem i j =>
    simp only [width] at w
    simp [overTuple,Formula.holds,w i (Nat.lt_succ_of_le (le_max_left i j)),
      w j (Nat.lt_succ_of_le (le_max_right i j))]
    all_goals exact eq_comm
  | bot => exact Iff.rfl
  | imp p q h k =>
    exact imp_congr (h (s := s) (t := t) fun i l => w i (lt_of_lt_of_le l (le_max_left _ _)))
      (k (s := s) (t := t) fun i l => w i (lt_of_lt_of_le l (le_max_right _ _)))
  | all p h =>
    exact ⟨fun v x => (h (pushed w x)).mp (v _ _ rfl),
      fun v x _ y => y.symm ▸ (h (pushed w x)).mpr (v x)⟩

end IU13B2.Dyadic.InternalTree.Loom
