import WeftEvery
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

open SyntaxAll
variable {O : IU11121.Forcing.Order V.toSets}
variable {φ : Formula}

def silverReversed (f : SilverLanguage.Formula (Fin 2)) := silverCode f ![1,0] Fin.elim0

theorem silver_reversed (M : Presentation O) (g : Generic O G)
    (f : SilverLanguage.Formula (Fin 2)) (x w : V.obj) :
    silverAt (extension M g) f (g.name x) (g.name w) ↔
      ∃ p ∈ G, Interpret V M.edges (Arg V w x x) (silverReversed f) p := by
  refine Iff.trans ?_ (satisfaction M g (silverReversed f) (Arg V w x x))
  symm
  refine silver_realize (V := extension M g) f ![1,0] ![g.name x,g.name w] _ ?_
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rw [Fin.eq_zero i]; rfl

def offers (V : ZFCModel.{0}) (φ : Formula) (L x p w : V.obj) :=
  Interpret V L (Arg V w x x) φ p

def canOffer (V : ZFCModel.{0}) (φ : Formula) (L x p w : V.obj) :=
  ∃ q, V.atPair L q p ∧ offers V φ L x q w

def wins (V : ZFCModel.{0}) (φ : Formula) (X R L x p w : V.obj) :=
  V.mem w X ∧ offers V φ L x p w ∧
    ∀ a, V.mem a X → V.atPair R a w → ¬ canOffer V φ L x p a

theorem dOffer (V : ZFCModel.{0}) (φ : Formula) (L x p w : Nat) :
    V.D (fun s => offers V φ (s L) (s x) (s p) (s w)) :=
  dArg V φ L p w x x

theorem dCanOffer (V : ZFCModel.{0}) (φ : Formula) (L x p w : Nat) :
    V.D (fun s => canOffer V φ (s L) (s x) (s p) (s w)) := by
  unfold canOffer
  apply D.some
  exact (D.atPair V (L+1) 0 (p+1)).both (dOffer V φ (L+1) (x+1) 0 (w+1))

theorem dWins (V : ZFCModel.{0}) (φ : Formula) (X R L x p w : Nat) :
    V.D (fun s => wins V φ (s X) (s R) (s L) (s x) (s p) (s w)) := by
  unfold wins
  repeat first | apply dOffer | apply dCanOffer | apply D.atom | apply D.atPair |
    apply D.both | apply D.every | apply D.neg | apply D.imp

end IU13B2.Dyadic.InternalTree.Loom
