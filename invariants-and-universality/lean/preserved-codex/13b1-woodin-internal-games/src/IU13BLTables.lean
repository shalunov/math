import IU13BWExtension

/-! Tables of forcing values on tuples of names. Every clause is
tested on the actual conditions and the actual ground tuple domain. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {n W U R S A B D i j p s X N : M.obj}

def SameOff (M : ZFCModel.{0}) (n i s t : M.obj) :=
  ∀ k, M.mem k n → k ≠ i → M.app s k = M.app t k

def Tuples (M : ZFCModel.{0}) (n W U : M.obj) :=
  (∀ s, M.mem s U → M.Map s n W) ∧
  (∃ s, M.mem s U) ∧
  ∀ i, M.mem i n → ∀ s, M.mem s U → ∀ x, M.mem x W →
    ∃ t, M.mem t U ∧ SameOff M n i s t ∧ M.app t i = x

def AtomTable (M : ZFCModel.{0}) (R S U i j A : M.obj) (eq : Prop) :=
  ∀ p s, M.atPair R p p → M.mem s U →
    (M.atPair A p s ↔
      (eq ∧ M.atPair S p (M.ordered (M.app s i) (M.app s j))) ∨
      (¬eq ∧ HasChild M R S p (M.app s i) (M.app s j)))

def NegTable (M : ZFCModel.{0}) (R U A B : M.obj) :=
  ∀ p s, M.atPair R p p → M.mem s U →
    (M.atPair B p s ↔ ∀ q, M.atPair R q p → ¬ M.atPair A q s)

def AndTable (M : ZFCModel.{0}) (R U A B D : M.obj) :=
  ∀ p s, M.atPair R p p → M.mem s U →
    (M.atPair D p s ↔ ∃ q r, M.atPair R p q ∧ M.atPair R p r ∧ M.atPair A q s ∧ M.atPair B r s)

def ExTable (M : ZFCModel.{0}) (R n U i A B : M.obj) :=
  ∀ p s, M.atPair R p p → M.mem s U →
    (M.atPair B p s ↔ ∃ t, M.mem t U ∧ SameOff M n i s t ∧ M.atPair A p t)

end IU13B1.Large.Lift
