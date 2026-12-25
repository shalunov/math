import IUEndModel1873PrintedTests
import Corollary512

/-! The model application in §18.7.3, return.tex lines 879–881. -/

open Set FirstOrder IU.Ch5

namespace InvariantsUniversality.EndModel
open Chapter4.Interval Chapter4.FiberTests GregoryFragment

universe v w y x p m t q k k₀ r s b

/-- Isomorphism on the actual space of models of Θ with universe ℕ. -/
def modelIso1873 {L : Language.{0,0}} (Θ : L.Theory) : Setoid (NatModel Θ) where
  r := NatIso
  iseqv := by
    constructor
    · intro A
      exact ⟨@Language.Equiv.refl L ℕ A.str⟩
    · rintro A B ⟨e⟩
      exact ⟨@Language.Equiv.symm L ℕ ℕ A.str B.str e⟩
    · rintro A B C ⟨e⟩ ⟨f⟩
      exact ⟨@Language.Equiv.comp L ℕ ℕ A.str B.str ℕ C.str f e⟩

section
variable {L : Language.{0,0}} [Countable L.Symbols] {Θ : L.Theory}
    {a : Ordinal.{0}} (hc : Countable (Iio a)) (ha : 0 < a)
    {Y : Type y} [MeasurableSpace Y] [StandardBorelSpace Y]
    {J : Type v} [Countable J] [Nonempty J] {I : Type w} {Tgt : I → Type s}
    [∀ i, MeasurableSpace (Tgt i)] [∀ i, StandardBorelSpace (Tgt i)] [∀ i, Nonempty (Tgt i)]
    (S T : I → Set J) (H : ∀ i, Setoid (Tgt i))
    (analytic : ∀ i, AnalyticBorelGraph (H i).r)
    (F : Setoid Y) (hClasses : ∃ x y, ¬ F.r x y)
    (below : Chapter1.Reduces F.r
      (FS (instantiatedPrintedIntervalTheorem 1
        (countableOrdinalDown hc (Order.one_le_iff_pos.mpr ha))).L 1).rel)
    (upper : Chapter1.Reduces (NatIso (T := Θ))
      (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel)

include analytic hClasses below upper

/-- A theory passing the type test supplies the lower reduction on the
very same ladder as the independently given upper reduction. -/
theorem printed1873_homogeneous_pairs_of_models_iff (pass : Pass Θ a) :
    letI := standardModels Θ
    EveryPrinted1873SystemHasOneOrderedCopy.{0,v,w,0,y,x,p,m,t,q,k,k₀,r,s,b}
      (instantiatedPrintedIntervalTheorem 1
        (countableOrdinalDown hc (Order.one_le_iff_pos.mpr ha))) S T (fun i => (H i).r)
      (modelIso1873 Θ) F ↔
      PrintedFirstJumpLiteralPosetPinned F ∧
        ∀ j, CutAdmissible (a := a) (instantiatedPrintedIntervalTheorem a hc).L
          S T (fun i => (H i).r) j → Chapter1.cut j univ < a := by
  let := standardModels Θ
  exact printed1873_common_answers_homogeneous_pairs_iff hc ha S T H analytic
    (modelIso1873 Θ) F hClasses below
    ⟨ind_test (instantiatedPrintedIntervalTheorem a hc).L pass hc, upper⟩

/-- The inclusion clause of §5.1.2 also permits a passing complete
extension of Θ. The upper bound and the entire conclusion concern Θ. -/
theorem printed1873_homogeneous_pairs_of_models_extension_iff
    {Θ' : L.Theory} (sub : Θ ⊆ Θ') (complete : Θ'.IsComplete) (pass : Pass Θ' a) :
    letI := standardModels Θ
    EveryPrinted1873SystemHasOneOrderedCopy.{0,v,w,0,y,x,p,m,t,q,k,k₀,r,s,b}
      (instantiatedPrintedIntervalTheorem 1
        (countableOrdinalDown hc (Order.one_le_iff_pos.mpr ha))) S T (fun i => (H i).r)
      (modelIso1873 Θ) F ↔
      PrintedFirstJumpLiteralPosetPinned F ∧
        ∀ j, CutAdmissible (a := a) (instantiatedPrintedIntervalTheorem a hc).L
          S T (fun i => (H i).r) j → Chapter1.cut j univ < a := by
  let := standardModels Θ
  exact printed1873_common_answers_homogeneous_pairs_iff hc ha S T H analytic
    (modelIso1873 Θ) F hClasses below
    ⟨ind_test_extension (instantiatedPrintedIntervalTheorem a hc).L sub complete pass hc, upper⟩

end

#print axioms modelIso1873
#print axioms printed1873_homogeneous_pairs_of_models_iff
#print axioms printed1873_homogeneous_pairs_of_models_extension_iff

end InvariantsUniversality.EndModel
