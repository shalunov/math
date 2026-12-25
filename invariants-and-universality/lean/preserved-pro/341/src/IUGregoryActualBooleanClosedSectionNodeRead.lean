import IUGregoryActualBooleanRankReader
import IUGregoryActualLiteralValueListSectionTree
import IUGregoryActualOriginalComparisonBank
import IUGregoryActualForcesBorelCore

namespace InvariantsUniversality.GregoryFragment.BooleanTreeRank
open Set Function MeasureTheory
open InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.OpenJoining1042.GuardedTrees InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.GregoryFragment.ClosedCodeWitness
open scoped Classical
universe u

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- Work below one actual nonzero Boolean condition; the same countable
cover test used at top works without passing to a different algebra. -/
theorem actual_enumeration_le_of_reads (V : ℕ→ℕ→B) (c : EnumerationTest) (p : B)
    (D : Set (Set B)) (cD : D.Countable) (tops : ∀ X∈D,sSup X=⊤)
    (sound : ∀ R : BooleanRead B,R.respects D → p∈R.yes →
      c.eval (booleanReadEnumeration R V)) :
    p ≤ enumerationBooleanValue V c := by
  by_contra no
  let v := enumerationBooleanValue V c
  let neg := p ⊓ vᶜ
  have nonzero : neg≠⊥ := by
    intro eq
    exact no (disjoint_compl_right_iff.mp (disjoint_iff_inf_le.mpr eq.le))
  obtain ⟨R,hit,respect⟩ := exists_booleanRead_respecting
    (cD.union (enumerationBooleanCovers_countable V c))
    (by rintro X (h | h); exact tops X h; exact enumerationBooleanCovers_top V c h)
    nonzero
  have positive := sound R (fun X h=>respect X (Or.inl h)) (R.up hit inf_le_left)
  have truth := (enumerationBoolean_read V c R (fun X h=>respect X (Or.inr h))).mpr positive
  exact R.not_compl truth (R.up hit inf_le_right)

noncomputable def literalSectionNodeCode (F : Set ForbiddenCylinder) (t : List ℕ) : EnumerationTest :=
  Classical.choose (EnumerationTest.exists_code_of_borel
    (literalSectionTree_node_clopen (R:={p : ValueList×Baire | AvoidsForbidden F p.1 p.2}) t
      |>.isOpen.measurableSet))

theorem literalSectionNodeCode_exact (F : Set ForbiddenCylinder) (t : List ℕ) (q : ValueList) :
    (literalSectionNodeCode F t).eval q ↔ t∈(literalOriginalSectionTree F q).carrier := by
  let M := (literalSectionTree_node_clopen
    (R:={p : ValueList×Baire | AvoidsForbidden F p.1 p.2}) t).isOpen.measurableSet
  exact (Set.ext_iff.mp (Classical.choose_spec (EnumerationTest.exists_code_of_borel M)) q).symm

noncomputable def literalNodeValue (V : ℕ→ℕ→B) (F : Set ForbiddenCylinder) (t : List ℕ) : B :=
  enumerationBooleanValue V (literalSectionNodeCode F t)

noncomputable def literalNodeCovers (V : ℕ→ℕ→B) (F : Set ForbiddenCylinder) : Set (Set B) :=
  ⋃ t : List ℕ,enumerationBooleanCovers V (literalSectionNodeCode F t)

theorem literalNodeCovers_countable (V : ℕ→ℕ→B) (F : Set ForbiddenCylinder) :
    (literalNodeCovers V F).Countable :=
  Set.countable_iUnion fun t => enumerationBooleanCovers_countable V (literalSectionNodeCode F t)

theorem literalNodeCovers_top (V : ℕ→ℕ→B) (F : Set ForbiddenCylinder) :
    ∀ C∈literalNodeCovers V F,sSup C=⊤ := by
  intro C h
  obtain ⟨t,ht⟩ := mem_iUnion.mp h
  exact enumerationBooleanCovers_top V (literalSectionNodeCode F t) ht

theorem literalNodeValue_read (V : ℕ→ℕ→B) (F : Set ForbiddenCylinder)
    (R : BooleanRead B) (respect : R.respects (literalNodeCovers V F)) (t : List ℕ) :
    literalNodeValue V F t∈R.yes ↔ t∈(literalOriginalSectionTree F (booleanReadEnumeration R V)).carrier :=
  (enumerationBoolean_read V _ R (fun C h=>respect C (mem_iUnion.mpr ⟨t,h⟩))).trans
    (literalSectionNodeCode_exact F t _)

theorem literalNodeValue_down (V : ℕ→ℕ→B) (F : Set ForbiddenCylinder) (t : List ℕ) (i : ℕ) :
    literalNodeValue V F (t++[i]) ≤ literalNodeValue V F t := by
  apply actual_enumeration_le_of_reads V (literalSectionNodeCode F t) _ (literalNodeCovers V F)
    (literalNodeCovers_countable V F) (literalNodeCovers_top V F)
  intro R h hChild
  let T := literalOriginalSectionTree F (booleanReadEnumeration R V)
  exact (literalSectionNodeCode_exact F t _).mpr
    (T.parent t i ((literalNodeValue_read V F R h _).mp hChild))

end InvariantsUniversality.GregoryFragment.BooleanTreeRank

#print axioms InvariantsUniversality.GregoryFragment.BooleanTreeRank.actual_enumeration_le_of_reads
#print axioms InvariantsUniversality.GregoryFragment.BooleanTreeRank.literalNodeValue_down
