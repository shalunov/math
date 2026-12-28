import IU13BSparseDemand

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

def Answer (M : ZFCModel.{0}) (E R x b r : M.obj) :=
  ∃ y, IU11121.Extension.Reads M E r y b ∧ Row M R r x y

def Echo (M : ZFCModel.{0}) (E D R p a b : M.obj) :=
  ∀ q x, M.atPair E q p → IU11121.Extension.Reads M E q x a →
    Demand M E D q (Answer M E R x b)

def Mirrors (M : ZFCModel.{0}) (E D R : M.obj) :=
  ∀ p a b, M.atPair E p p → Row M R p a b →
    Echo M E D R p a b ∧ Echo M E D R p b a

def Except (M : ZFCModel.{0}) (E R a b r : M.obj) :=
  ∃ x, IU11121.Extension.Reads M E r x a ∧
    ∀ s y, M.atPair E s r → IU11121.Extension.Reads M E s y b → Row M R s x y

def Splits (M : ZFCModel.{0}) (E D R : M.obj) :=
  ∀ p a b, M.atPair E p p → Row M R p a b →
    Demand M E D p (fun r => Except M E R a b r ∨ Except M E R b a r)

def Affirms (M : ZFCModel.{0}) (E D p a b : M.obj) :=
  ∃ y, IU11121.Extension.Reads M E p y b ∧ ∃ R, Row M R p a y ∧ Mirrors M E D R

def Opposes (M : ZFCModel.{0}) (E D p a b : M.obj) :=
  ∃ R, Splits M E D R ∧ ∀ q v, M.atPair E q p → IU11121.Extension.Reads M E q v b → Row M R q a v

def Assertion (M : ZFCModel.{0}) (yes : Bool) (E D p a b : M.obj) :=
  if yes then Affirms M E D p a b else Opposes M E D p a b

def Evidence (M : ZFCModel.{0}) (yes : Bool) (C E D r K f U b x y t : M.obj) :=
  ∃ u v p i j, Checked M C x u ∧ Checked M C y v ∧ M.mem t C ∧ M.atPair E t p ∧
    i = rawOrderedName M p u v ∧ j = rawOrderedName M p b u ∧
    Affirms M E D t r K ∧ Affirms M E D t i f ∧ Assertion M yes E D t j U

theorem echo_step (o : Ordered M C E) (l : Echo M E D R p a b) : Step M E R p a b := by
  intro q x h u
  obtain ⟨X,_,d,g⟩ := l q x h u
  obtain ⟨r,m,k⟩ := d q (o.1 _ (o.2.1 _ _ h).1)
  obtain ⟨y,b,w⟩ := g _ k
  exact ⟨r,y,m,b,w⟩

end IU13B1.Sparse
