import IU13BMountCurrentLetters
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.RankClock IU13B1.NativeGstar
namespace Current
variable {Clock Γ k i j m β s u v q e Z Y L N α γ b τ φ σ θ χ : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 42000000

open Rule5.HistoryMark
def Visible (M : ZFCModel.{0}) (D one s n l r : M.obj) :=
  ∀ i, M.mem i n → ∃ j o, M.atPair D i j ∧ o = M.succ j ∧
    (M.atPair s j one ↔ M.mem i l) ∧ (M.atPair s o one ↔ M.mem i r)

/-- The packed witness is tested on every completed pair of input positions.
The natural word coordinate is vacuous and still has the current length. -/
def Slice (M : ZFCModel.{0}) (D one T δ s f n : M.obj) :=
  ∃ v l r z a x g, M.mem v T ∧ packedFields M v n l r z a x g ∧
    M.sub l n ∧ M.sub r n ∧ M.sub z n ∧ M.sub a n ∧ M.sub x n ∧ M.Map g n δ ∧
    Visible M D one s n l r ∧
    ∀ i, M.mem i n → ∃ w, M.atPair f i w ∧ Digit M one w i z a x g

def Windows (M : ZFCModel.{0}) (D one Ω T δ k s f : M.obj) :=
  ∀ n m, M.mem n Ω → M.sub n k → M.atPair D n m → M.sub m k → Slice M D one T δ s f n

def Tree (M : ZFCModel.{0}) (D T δ Γ S : M.obj) :=
  ∀ p, M.mem p S ↔ ∃ k s t f, p = M.ordered (M.ordered s t) f ∧ M.mem k M.omega ∧
    M.Map s k M.two ∧ M.Map t k M.omega ∧ M.Map f k Γ ∧ Windows M D M.one M.omega T δ k s f

theorem Tree.read (tree : Tree M Clock T δ Γ S) :
    M.mem (M.ordered (M.ordered s t) f) S ↔
    ∃ k, M.mem k M.omega ∧ M.Map s k M.two ∧ M.Map t k M.omega ∧ M.Map f k Γ ∧
      Windows M Clock M.one M.omega T δ k s f := by
  refine (tree _).trans ⟨?_,fun ⟨k,h⟩ => ⟨k,s,t,f,rfl,h⟩⟩
  rintro ⟨k,a,b,c,eq,h⟩
  obtain ⟨e,rfl⟩ := ordered_inj (M := M) eq
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  exact ⟨k,h⟩

end Current
end Arena
end IU13B1.Neeman
