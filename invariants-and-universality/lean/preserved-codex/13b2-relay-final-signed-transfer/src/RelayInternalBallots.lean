import RelayInternalBallot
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

def canRefute (V : ZFCModel.{0}) (φ : Formula) (A : V.obj) :=
  ∀ L p (s : Nat → V.obj), V.mem L A → V.mem p A → (∀ i, V.mem (s i) A) →
  (∃ x, blocksAll V φ L (push x s) p) → ∃ x, V.mem x A ∧ blocksAll V φ L (push x s) p

theorem pushed_blocks (V : ZFCModel.{0}) (φ : Formula) (a b : Nat) (r : Nat → Nat) :
    V.D (fun s => blocksAll V φ (s a) (push (s 0) (fun i => s (r i))) (s b)) := by
  apply (dBlocks V φ a b (push 0 r)).congr
  intro s
  have e : (fun i => s (push 0 r i)) = push (s 0) (fun i => s (r i)) := by
    funext i
    cases i <;> rfl
  rw [e]

theorem need_refute (V : ZFCModel.{0}) (φ : Formula) : Needs V (canRefute V φ) := by
  apply (selection _ (pushed_blocks V φ 1 2 (fun i => i+3))).gives
  intro A h L p s i j m
  apply h (push L (push p s))
  rintro (_|_|n)
  · exact i
  · exact j
  exact m n

theorem ask_all_decide (V : ZFCModel.{0}) (φ : Formula) :
    Needs V (askCut V (testsAll V φ)) := by
  apply ask_cut
  intro a b r
  apply (dInterpret V (.all φ) a b r).either
  apply D.some
  exact pushed_blocks V φ (a+1) (b+1) (fun i => r i+1)

def needBallots (V : ZFCModel.{0}) : Formula → V.obj → Prop
  | .eq _ _ | .mem _ _ | .bot => fun _ => True
  | .imp a b => fun A => (askCut V (choosable V a) A ∧ askCut V (choosable V b) A) ∧
      needBallots V a A ∧ needBallots V b A
  | .all a => fun A => (askCut V (choosable V a) A ∧ askCut V (testsAll V a) A) ∧
      canRefute V a A ∧ needBallots V a A

theorem ballots (V : ZFCModel.{0}) (φ : Formula) : Needs V (needBallots V φ) := by
  induction φ with
  | eq | mem | bot => exact ⟨[],fun _ _ => trivial⟩
  | imp a b i j => exact ((ask_decide V a).both (ask_decide V b)).both (i.both j)
  | all a i => exact ((ask_decide V a).both (ask_all_decide V a)).both ((need_refute V a).both i)

end IU13B2.Dyadic.InternalTree.Loom
