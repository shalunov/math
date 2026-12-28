import IU13BNativePayloadAdvance

namespace IU13B1.RankClock
open IU16410 IU16410.ZFCModel

def SignedColumns (M : ZFCModel.{0}) (w mode a b j l r s : M.obj) :=
  ∃ w₁ w₂ w₃ w₄ w₅,
    w = M.ordered mode w₁ ∧ w₁ = M.ordered a w₂ ∧ w₂ = M.ordered b w₃ ∧
    w₃ = M.ordered j w₄ ∧ w₄ = M.ordered l w₅ ∧ w₅ = M.ordered r s

def PreservedColumns (M : ZFCModel.{0}) (n mode w w' : M.obj) :=
  ∃ a b j l r s a' b' j' l' r' s',
    SignedColumns M w mode a b j l r s ∧ SignedColumns M w' mode a' b' j' l' r' s' ∧
    (∀ i, M.mem i n → (M.mem i a ↔ M.mem i a') ∧ (M.mem i b ↔ M.mem i b')) ∧
    M.sub j j' ∧ M.sub l l' ∧ M.sub r r' ∧ M.sub s s'

/-- An annotated arc follows the actual original physical arc and
    preserves every old certificate bit and graph decision. -/
def SignedArc (M : ZFCModel.{0}) (n mode L v v' : M.obj) :=
  ∃ q w q' w', v = M.ordered q w ∧ v' = M.ordered q' w' ∧
    M.atPair L q q' ∧ PreservedColumns M n mode w w'

theorem native_signed_arc_def (M : ZFCModel.{0}) (n mode L v v' : Nat) :
    M.D (fun t => SignedArc M (t n) (t mode) (t L) (t v) (t v')) := by
  unfold SignedArc PreservedColumns SignedColumns
  sets16410

theorem native_signed_arcs (M : ZFCModel.{0}) (A B n L mode : M.obj) :
    ∃ R, M.Rel A B R (SignedArc M n mode L) := by
  exact M.relate A B (push n (push mode (M.env L)))
    (fun t => SignedArc M (t 2) (t 3) (t 4) (t 0) (t 1))
    (by simpa [push] using native_signed_arc_def M 5 6 7 0 1)

end IU13B1.RankClock
