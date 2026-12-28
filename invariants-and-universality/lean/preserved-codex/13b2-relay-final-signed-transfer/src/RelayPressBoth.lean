import RelayPressCodeFormula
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

def signAt (V : ZFCModel.{0}) (A X : V.obj) (l : List Formula)
    (π z a b x y : V.obj) (β : Prop) :=
  ((V.atPair A x y ↔ β) ↔ signedAmong V X l π z a b x y β)

theorem Recordable.signAt (V : ZFCModel.{0}) (l : List Formula)
    (A X π z a b x y : Nat) (β : Prop) :
    Recordable V (fun s => signAt V (s A) (s X) l (s π) (s z) (s a) (s b) (s x) (s y) β) := by
  have k : Recordable V (fun _ => β) := by
    by_cases u : β
    · exact (Recordable.bot V).neg.congr (fun _ => iff_of_true (by simp) u)
    exact (Recordable.bot V).congr (fun _ => iff_of_false id u)
  exact ((Recordable.atPair V A x y).iff k).iff (Recordable.signedAmong V l β X π z a b x y)

theorem sign_pair :
    bothDiagrams V A X l π z a b ↔
      ∀ x y, V.mem x X → V.mem y X →
        signAt V A X l π z a b x y True ∧ signAt V A X l π z a b x y False := by
  constructor
  · exact fun h x y i j => ⟨h _ _ i j True,h _ _ i j False⟩
  intro h x y i j β
  by_cases u : β
  · rw [propext (iff_true_intro u)]
    exact (h _ _ i j).1
  rw [eq_false u]
  exact (h _ _ i j).2

theorem Recordable.bothDiagrams (V : ZFCModel.{0}) (l : List Formula)
    (A X π z a b : Nat) :
    Recordable V (fun s => bothDiagrams V (s A) (s X) l (s π) (s z) (s a) (s b)) := by
  simp only [sign_pair]
  repeat first | apply Recordable.signAt | apply Recordable.atom | apply Recordable.imp | apply Recordable.every | apply Recordable.both

def representsAt (V : ZFCModel.{0}) (A D π : V.obj) (l : List Formula) (i t : V.obj) :=
  ∃ X d z a b, V.atPair D i X ∧ packedTests V π d z a b t ∧ bothDiagrams V A X l d z a b

theorem representing_relation (V : ZFCModel.{0}) (A D π : V.obj) (l : List Formula) :
    ∃ R, V.Rel V.omegaTwo (C V) R (representsAt V A D π l) := by
  have h : Recordable V (fun s => representsAt V (s 2) (s 3) (s 4) l (s 0) (s 1)) := by
    unfold representsAt
    repeat first | apply Recordable.atPair | apply Recordable.packedTests | apply Recordable.bothDiagrams | apply Recordable.some | apply Recordable.both
  exact h.relate V.omegaTwo (C V) (push A (push D (V.env π)))

end IU13B2.Dyadic.InternalTree.Loom
