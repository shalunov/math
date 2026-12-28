import IU13BStretchRecover

namespace IU13B1.Stretch
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3500000
open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G Z : Set M.obj} {I : N.obj}
open Cross InternalTree.Construction InternalTree InternalTree.Reading InternalTree.SyntaxAll
open IU13B1.Sparse IU13B1.Motion
variable {yes : Bool} {θ : Formula} {π τ σ δ : M.obj}

variable (L : Presentation P)

def Spec (L : Presentation P) (C E π F w t H : M.obj) {G} (z : Generic P G) :=
  Mark (extension L z) (check L z C) (check L z E) (check L z π) (z.name F)
    (check L z w) (check L z t) (extension L z).omega (z.name H)

theorem stabilize (z : Generic P G) (hp : p ∈ G) (h₀ : Spec L C E π F w t H z) :
    ∃ r, Refines P r p ∧ ∀ {Z}, ∀ z' : Generic P Z, r ∈ Z → Spec L C E π F w t H z' := by
  obtain ⟨c,hc⟩ := labels_total M L.carrier C
  obtain ⟨e,he⟩ := labels_total M L.carrier E
  obtain ⟨u,hu⟩ := labels_total M L.carrier π
  obtain ⟨a,ha⟩ := labels_total M L.carrier w
  obtain ⟨b,hb⟩ := labels_total M L.carrier t
  obtain ⟨o,ho⟩ := labels_total M L.carrier M.omega
  let s := push c (push e (push u (push F (push a (push b (push o (M.env H)))))))
  obtain ⟨φ,k⟩ := mark_formula
  have eq {Z} (y : Generic P Z) : Spec L C E π F w t H y ↔ φ.holds y.mem (y.name ∘ s) := by
    refine Iff.trans ?_ (k (extension L y) (y.name ∘ s)).symm
    unfold Spec
    have oh : (extension L y).omega = y.name o :=
      (checkInclusion L y).natural.symm.trans (check_eq L y ho)
    rw [check_eq L y hc,check_eq L y he,check_eq L y hu,check_eq L y ha,check_eq L y hb,oh]
    rfl
  obtain ⟨a',i,j⟩ := (z.truth s φ).mp ((eq z).mp h₀)
  obtain ⟨r,_,l,v⟩ := z.directed _ hp _ i
  exact ⟨r,l,fun y h => (eq y).mpr ((y.truth s φ).mpr ⟨a',y.weaker _ h _ v,j⟩)⟩

end IU13B1.Stretch
