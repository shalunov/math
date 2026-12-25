import IUGregoryActualGammaOneBaireJointAcceptance
import IUGregoryActualGammaFixedPartialNumeralObjects
import IUGregoryActualGammaTreeSeedRunsBoundedProgram
import IUGregoryActualGammaPhysicalInputTreeBank
import IUGregoryActualPhysicalGammaNumericChartCompleteness
import IUGregoryActualAnalyticOneRowAddressTemplate
import IUGregoryActualPositiveOmegaTables
import IUGregoryActualHCAuxiliaryAxioms

namespace InvariantsUniversality.GregoryFragment
open Set Function
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical

/-- Literal positive Γ certificate: seed the genuine forbidden
tree and the four fixed partial command graphs along with the
original σ in the genuine HC hull. The whole numerical address
graph is *not* seeded: it is evaluated in that same model's actual
WF part by the bounded program.
As in the printed positive direction, the already true original
formula is in the countable transitive hull; here its actual
physical shape is checked in that very same raw presentation. -/
theorem actualGregoryOneBaireAcceptance_complete
    (index : ℕ→ForbiddenCylinder) (onto : Surjective index) (F : Set ForbiddenCylinder) (D : Type)
    (R : RelationTape D) (hu : ¬Countable D)
    (truth : RawSatisfies R (analyticCommitmentSentence F)) :
    ∃ w : Baire,(actualAnalyticGammaCode index F,w)∈actualGregoryOneBaireAcceptance := by
  classical
  let sigma := analyticCommitmentSentence F
  let bits (j : ℕ) : Bool := decide (index j∈F)
  let tree := HCUniverse.gammaActualInputTree bits
  obtain ⟨T,literal⟩ := analyticCommitmentSentence_exact_literal_address_template
  let cmd := gammaLiteralCommandByNumber T
  let fixed := HCUniverse.gammaActualPartialNumeralGraph (gammaFixedArm cmd)
  let picked := HCUniverse.gammaActualPartialNumeralGraph (gammaPickArm index onto cmd)
  let yes := HCUniverse.gammaActualPartialNumeralGraph (gammaYesArm cmd)
  let no := HCUniverse.gammaActualPartialNumeralGraph (gammaNoArm cmd)
  let seed : Set ActualHC := insert tree (insert fixed (insert picked (insert yes {no})))
  have hc : seed.Countable := by
    exact ((((Set.countable_singleton no).insert yes).insert picked).insert fixed).insert tree
  obtain ⟨H,N,rank,root,inH,hRoot,hC,⟨tables⟩⟩ :=
    positive_omega_presentation_from_uncountable_original_model seed hc sigma R hu truth
  let C := N.code rank
  obtain ⟨ta,hTa⟩ := N.covers (inH (show tree∈seed by simp [seed]))
  obtain ⟨fi,hFi⟩ := N.covers (inH (show fixed∈seed by simp [seed]))
  obtain ⟨pk,hPk⟩ := N.covers (inH (show picked∈seed by simp [seed]))
  obtain ⟨yi,hYi⟩ := N.covers (inH (show yes∈seed by simp [seed]))
  obtain ⟨ni,hNi⟩ := N.covers (inH (show no∈seed by simp [seed]))
  have nums (n : ℕ) : N.physical.val (N.numAddress n)=HCUniverse.numeral n := N.numeral_read n
  have treeExact := N.physical.gammaActualInputTree_reads (C:=C) N.numAddress nums rfl bits hTa
  have ext : ∀ x y,(∀ z,C.R z x↔C.R z y)→x=y := hC.2.1
  have fixedExact := N.physical.gammaActualPartialNumeralGraph_reads N.numAddress nums ext (gammaFixedArm cmd) hFi
  have pickExact := N.physical.gammaActualPartialNumeralGraph_reads N.numAddress nums ext (gammaPickArm index onto cmd) hPk
  have yesExact := N.physical.gammaActualPartialNumeralGraph_reads N.numAddress nums ext (gammaYesArm cmd) hYi
  have noExact := N.physical.gammaActualPartialNumeralGraph_reads N.numAddress nums ext (gammaNoArm cmd) hNi
  obtain ⟨chart,sameRoot,_old,rawChart⟩ :=
    N.physical.actualGamma_complete_numeric_chart_of_physical_root N.numAddress nums sigma hRoot
  obtain ⟨result,packet⟩ :=
    actual_gammaPacket_literal_graph_formed_from_physical_tree (C:=C) hC F index onto
      treeExact T (literal F) fixedExact pickExact yesExact noExact chart rawChart
  exact actualGregoryOneBaireAcceptance_of_exact_data index F tables hC result.val ta chart sameRoot packet
    ⟨N.printed_choice,N.printed_every_set_countable⟩ treeExact

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.actualGregoryOneBaireAcceptance_complete
