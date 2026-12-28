import WeftRelative
import Mathlib.ModelTheory.Semantics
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

open FirstOrder

/-- The exact language used by the validators, with no constants. -/
abbrev SilverLanguage : Language.{0,0} := ⟨fun _ => Empty, fun n => PLift (n = 2)⟩

@[instance_reducible]
def silverStructure (V : ZFCModel.{0}) : SilverLanguage.Structure V.obj where
  funMap := fun {_} f => nomatch f
  RelMap := fun {n} r v =>
    let w : Fin 2 → V.obj := (show n = 2 from r.down) ▸ v
    V.mem (w 0) (w 1)

variable {α : Type}

def silverSlot : SilverLanguage.Term α → α
  | .var i => i
  | .func f _ => nomatch f

def silverPair {k : Nat} (r : SilverLanguage.Relations k) (u : Fin k → Nat) : Formula :=
  let w : Fin 2 → Nat := (show k = 2 from r.down) ▸ u
  .mem (w 0) (w 1)

def silverCode : ∀ {k : Nat}, SilverLanguage.BoundedFormula α k →
    (α → Nat) → (Fin k → Nat) → Formula
  | _, .falsum, _, _ => .bot
  | _, .equal u v, a, b => .eq (Sum.elim a b (silverSlot u)) (Sum.elim a b (silverSlot v))
  | _, .rel r u, a, b => silverPair r fun i => Sum.elim a b (silverSlot (u i))
  | _, .imp f g, a, b => .imp (silverCode f a b) (silverCode g a b)
  | _, .all f, a, b => .all (silverCode f (Nat.succ ∘ a) (Fin.snoc (Nat.succ ∘ b) 0))

def silverHolds (V : ZFCModel.{0}) (φ : SilverLanguage.Sentence) :=
  @FirstOrder.Language.Sentence.Realize SilverLanguage V.obj (silverStructure V) φ

def silverSentence (φ : SilverLanguage.Sentence) : Formula :=
  silverCode φ Empty.elim Fin.elim0

end IU13B2.Dyadic.InternalTree.Loom
