import IUGregoryActualOriginalComparisonBank
import IUGregoryActualSafeFixedTreeDiagonalReflection
import IUGregoryActualUncountableCommitmentBaireFamily
import IUGregoryActualClosedMapWitnessToBranch
import IUGregoryActualNamedBorelWitnessSelector
import IUGregoryActualClosedProjectionValue

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory EastonGround Topology
open InvariantsUniversality.GregoryCollapse
open InvariantsUniversality.GregoryCollapse.NamedClosedWitness
open InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.OpenJoining1042.ClosedTrees
open scoped Classical Topology

/-- The essential reflected Borel hull uses one concrete closed
projection code. On a bad ill-founded comparison source, an actual
ground branch transports the whole named witness into the original
closed relation; on one safe well-founded source, the checked guarded
forward map supplies literal Borel fiber codes for a witness selector. -/
theorem literal_fixed_safe_tree_borel_hull
    (T : ValueList→RootedTree)
    (nodeBorel : ∀ w,MeasurableSet {q | w∈(T q).carrier})
    (source : Baire→RootedTree) (ontoSource : Surjective source)
    (sourceClopen : ∀ w,IsClopen {a | w∈(source a).carrier})
    (e : ℕ→ForbiddenCylinder) (onto : Surjective e)
    (original : Set ForbiddenCylinder) (mapBank : Baire→Set ForbiddenCylinder)
    (originalExact : ∀ q w,AvoidsForbidden original q w↔Branch (T q) w)
    (mapExact : ∀ a q w,AvoidsForbidden (mapBank a) q w↔
      RootMap (source a) (T q) (decodeMap w))
    (originalSafe : ∀ (S : Set Cantor) [Infinite S],
      CollapseCondition.potentialProjectionValue (Subtype.val : S→Cantor) e original=⊤ →
      S.Countable)
    (badParam : badMapSources e mapBank=∅ ∨ ∃ f : Baire→Baire,Continuous f ∧
      range f=badMapSources e mapBank) :
    ∃ b : EnumerationTest,
      (∀ q,(∃ w,Branch (T q) w) → b.eval q) ∧
      ∀ (S : Set Cantor) [Infinite S],
        enumerationBooleanValue (CollapseCondition.groundBitEvent (Subtype.val : S→Cantor)) b=⊤ →
        S.Countable := by
  let c0 := bankCode e original
  have read0 (q : ValueList) :
      c0.eval q↔Branch (T (evenRead q)) (decodeJoinedWitness (oddRead q)) :=
    (bankCode_eval e onto original q).trans (originalExact _ _)
  have badValid : ∀ a∈badMapSources e mapBank,(source a).Valid := by
    intro a ha
    obtain ⟨S,hI,large,top⟩ := ha
    let _ : Infinite S := hI
    apply (valid_iff_noBranch _).mpr
    rintro ⟨z,hz⟩
    let V := CollapseCondition.groundBitEvent (Subtype.val : S→Cantor)
    let c := bankCode e (mapBank a)
    have readC (q : ValueList) : c.eval q↔RootMap (source a) (T (evenRead q))
        (decodeMap (decodeJoinedWitness (oddRead q))) :=
      (bankCode_eval e onto (mapBank a) q).trans (mapExact a _ _)
    obtain ⟨W,max⟩ := posetRO_actual_witness_maximum V c
    have hW : enumerationBooleanValue (joinedWitnessName V W) c=⊤ := max.trans top
    let Wp := coordinateWitnessPull W (mapBranchSlot z) mapBranchAtDigit
    have hWp : enumerationBooleanValue (joinedWitnessName V Wp) c0=⊤ :=
      joined_witness_root_map_forces_original_branch V W (source a) z hz T c c0 readC read0 hW
    have top0 : CollapseCondition.potentialProjectionValue (Subtype.val : S→Cantor) e original=⊤ := by
      apply top_unique
      change ⊤≤⨆ W' : DigitPartition (PosetRO (CollapseCondition S)),
        enumerationBooleanValue (joinedWitnessName V W') c0
      rw [←hWp]
      exact le_iSup (fun W' => enumerationBooleanValue (joinedWitnessName V W') c0) Wp
    exact large (originalSafe S top0)
  obtain ⟨a,aWF,aSafe⟩ :=
    exists_safe_actual_tree_of_bad_parametrized source ontoSource sourceClopen _ badParam badValid
  let E : Set ValueList := {q | ∃ f,RootMap (source a) (T q) f}
  have eqE : E={q | Match (source a) aWF T [] [] q} :=
    Set.ext (fun q=>rootMap_iff_guard (source a) aWF T q)
  have mE : MeasurableSet E := by
    rw [eqE]
    exact match_borel (source a) aWF T nodeBorel [] []
  obtain ⟨b,readB⟩ := EnumerationTest.exists_code_of_borel mE
  have test (q : ValueList) : b.eval q↔q∈E := (Set.ext_iff.mp readB q).symm
  obtain ⟨sel,mSel,selMap⟩ := fixed_wellFounded_rootMap_selector (source a) aWF T nodeBorel
  have fiberExists (i k : ℕ) : ∃ c : EnumerationTest,∀ q,c.eval q↔sel q i=k := by
    have h : Measurable (fun q=>sel q i) := (measurable_pi_apply i).comp mSel
    obtain ⟨c,eq⟩ := EnumerationTest.exists_code_of_borel (h (measurableSet_singleton k))
    exact ⟨c,fun q=>(Set.ext_iff.mp eq q).symm⟩
  choose fiber readFiber using fiberExists
  refine ⟨b,fun q h=>?_,?_⟩
  · obtain ⟨w,hw⟩ := h
    exact (test q).mpr (rootMap_from_branch (source a) (T q) hw)
  · intro S hl top
    let _ : Infinite S := hl
    by_contra nc
    let V := CollapseCondition.groundBitEvent (Subtype.val : S→Cantor)
    let c := bankCode e (mapBank a)
    have readC (q : ValueList) : c.eval q↔RootMap (source a) (T (evenRead q))
        (decodeMap (decodeJoinedWitness (oddRead q))) :=
      (bankCode_eval e onto (mapBank a) q).trans (mapExact a _ _)
    let W := namedCodeSelector V sel fiber readFiber
    have hW : enumerationBooleanValue (joinedWitnessName V W) c=⊤ :=
      joinedWitness_of_coded_selector V sel fiber readFiber b c
        (fun q w=>RootMap (source a) (T q) (decodeMap w)) readC
        (fun q h=>selMap q ((test q).mp h)) top
    have topMap : CollapseCondition.potentialProjectionValue (Subtype.val : S→Cantor) e (mapBank a)=⊤ := by
      apply top_unique
      change ⊤≤⨆ W' : DigitPartition (PosetRO (CollapseCondition S)),
        enumerationBooleanValue (joinedWitnessName V W') c
      rw [←hW]
      exact le_iSup (fun W' => enumerationBooleanValue (joinedWitnessName V W') c) W
    exact aSafe ⟨S,hl,nc,topMap⟩

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.literal_fixed_safe_tree_borel_hull

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory Topology EastonGround
open InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.GregoryCollapse
open InvariantsUniversality.GregoryFragment.ClosedCodeWitness
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical Topology

/-- Direct concrete-code assembly. The only remaining analytic input
is the genuine parametrization of bad comparison codes, not a
supplied hull or cross-presentation semantic transfer. -/
theorem actual_literal_borel_hull_of_bad_parametrization
    (F : Set ForbiddenCylinder) (e : ℕ→ForbiddenCylinder) (onto : Surjective e)
    (safeOriginal : ∀ (S : Set Cantor) [Infinite S],
      CollapseCondition.potentialProjectionValue (Subtype.val : S→Cantor) e F=⊤→S.Countable)
    (badParam : badMapSources e (originalComparisonBank F)=∅ ∨ ∃ f : Baire→Baire,
      Continuous f ∧ range f=badMapSources e (originalComparisonBank F)) :
    ∃ b : EnumerationTest,
      (∀ q,(∃ w,AvoidsForbidden F q w)→b.eval q) ∧
      ∀ (S : Set Cantor) [Infinite S],
        enumerationBooleanValue (CollapseCondition.groundBitEvent (Subtype.val : S→Cantor)) b=⊤→
          S.Countable := by
  obtain ⟨b,includesAll,safe⟩ := literal_fixed_safe_tree_borel_hull
    (literalOriginalSectionTree F)
    (fun w=>(literalSectionTree_node_clopen
      (R:={p : ValueList×Baire | AvoidsForbidden F p.1 p.2}) w).isOpen.measurableSet)
    sourceTreeFromTape sourceTreeFromTape_surjective
    sourceTreeFromTape_node_clopen e onto F
    (originalComparisonBank F) (fun q w=>(literalOriginalSectionTree_branch_iff F q w).symm)
    (originalComparisonBank_exact F) safeOriginal badParam
  exact ⟨b,fun q h=>includesAll q (h.imp fun w hw=>(literalOriginalSectionTree_branch_iff F q w).mpr hw),safe⟩

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.actual_literal_borel_hull_of_bad_parametrization


namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory EastonGround
open InvariantsUniversality.GregoryCollapse
open InvariantsUniversality.HomogeneousHost
open scoped Classical

/-- Reflect the given original closed bank after actual Γ analyticity.
The safe well-founded source and the Borel code are constructed from
literal comparison trees and the sound same-name selector read. -/
theorem actual_literal_borel_hull_from_analytic_commitment_models
    (F : Set ForbiddenCylinder) (e : ℕ→ForbiddenCylinder) (onto : Surjective e)
    (safe : ∀ (S : Set Cantor) [Infinite S],
      CollapseCondition.potentialProjectionValue (Subtype.val : S→Cantor) e F=⊤→S.Countable)
    (gamma : AnalyticSet (actualUncountableCommitmentModelSet (originalComparisonBank F))) :
    ∃ b : EnumerationTest,
      (∀ q,(∃ w,AvoidsForbidden F q w)→b.eval q) ∧
      ∀ (S : Set Cantor) [Infinite S],
        enumerationBooleanValue (CollapseCondition.groundBitEvent (Subtype.val : S→Cantor)) b=⊤→
          S.Countable :=
  actual_literal_borel_hull_of_bad_parametrization F e onto safe
    (actual_badMapSources_parametrized_of_Gamma_analytic e onto (originalComparisonBank F) gamma)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_literal_borel_hull_from_analytic_commitment_models
