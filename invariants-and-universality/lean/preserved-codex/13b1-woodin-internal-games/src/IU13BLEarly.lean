import IU13BLSigmaCodes
import IU13BRankOccurs
import IU13BProjBaire

/-! A candidate parameter is selected using an internally defined
relation. The existential Baire witness must have a code in a prior
row. The universal quantifier is over the entire final Baire space. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M E : ZFCModel.{0}} (e : Inclusion M E)
  {F d k r x y a b n s t p q z u v i j W : M.obj}
open IU16410.ZFCModel.Columns13B1 IU13B1.Reflection
variable {B A S α h P : M.obj}

def Early (M : ZFCModel.{0}) (o B α h k r x y : M.obj) :=
  ∃ a c, M.Map a o o ∧ BCode M h a c ∧ Occurs M B α c ∧
    ∀ b, M.Map b o o → Hit M o k r x y a b

def FitsStage (M : ZFCModel.{0}) (o B h k A α r : M.obj) :=
  Occurs M B α r ∧ ∀ x y, Occurs M B α x → Occurs M B α y →
    (M.atPair A x y ↔ Early M o B α h k r x y)

theorem dEarly (M : ZFCModel.{0}) (o B α h k r x y : Nat) :
    M.D (fun s => Early M (s o) (s B) (s α) (s h) (s k) (s r) (s x) (s y)) := by
  unfold Early
  repeat first | apply dBCode | apply dOccurs | apply dHit | apply ZFCModel.D.graph |
    apply ZFCModel.D.some | apply ZFCModel.D.every | apply ZFCModel.D.both | apply ZFCModel.D.imp

theorem dFitsStage (M : ZFCModel.{0}) (o B h k A α r : Nat) :
    M.D (fun s => FitsStage M (s o) (s B) (s h) (s k) (s A) (s α) (s r)) := by
  unfold FitsStage
  repeat first | apply dEarly | apply dOccurs | apply ZFCModel.D.atPair |
    apply ZFCModel.D.iff | apply ZFCModel.D.every | apply ZFCModel.D.both | apply ZFCModel.D.imp

theorem early_relation (M : ZFCModel.{0}) (S B h k A : M.obj) :
    ∃ V, M.Rel S (M.power M.omega) V (FitsStage M M.omega B h k A) := by
  obtain ⟨V,p⟩ := M.relate S (M.power M.omega) (push M.omega (push B (push h (push k (M.env A)))))
    (fun s => FitsStage M (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1)) (dFitsStage M 5 6 7 8 9 0 1)
  exact ⟨V,p⟩

end IU13B.ModelBT.Wadge.Projective
