import IUGregoryActualC1GammaCertificateProjection
import IUGregoryActualGammaOneBaireSound
import IUGregoryActualGammaOneBaireComplete
import IUGregoryActualFixedClassifierAndGammaInputs
import IUGregoryActualFixedHullWithCertificate
import IUGregoryPrintedFirstJumpConditionalThreeArms
import IUGregoryActualFirstGammaHullOnOwnWire

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory EastonGround
open InvariantsUniversality.GregoryCollapse InvariantsUniversality.HomogeneousHost InvariantsUniversality.GregoryPairs
open InvariantsUniversality.GregoryFragment.ClosedCodeWitness
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical
universe gregoryFirstWireX

/-- The first (analytic) Γ input for the exact original closed
comparison graph. Its Borel witness relation is the same one
decoded raw packet on both directions. No supplied Γ classifier,
uniformized witnesses, or independent second positive model. -/
theorem fixedComparisonGamma_from_actual_one_baire_witness
    (cH : EnumerationTest) (L : BorelReadBank) :
    FixedComparisonGammaCertificate cH L := by
  let _ : Countable ForbiddenCylinder := forbiddenCylinder_countable
  let _ : Nonempty ForbiddenCylinder := ⟨⟨0,Fin.elim0,Fin.elim0⟩⟩
  obtain ⟨e,onto⟩ := exists_surjective_nat ForbiddenCylinder
  refine ⟨e,onto,actualGregoryOneBaireAcceptance,actualGregoryOneBaireAcceptance_borel,?_,?_⟩
  · intro a w ok
    exact actualGregoryOneBaireAcceptance_sound e (originalComparisonBank (originalClosedBank cH L) a) w ok
  · intro a D R hu sat
    exact actualGregoryOneBaireAcceptance_complete e onto
      (originalComparisonBank (originalClosedBank cH L) a) D R hu sat

/-- One original classifier, one fixed original closed code, and
the actual Γ witness. This replaces only the analytic input to the
fixed-code hull, not its separate post-hull proper-pair production. -/
theorem originalClassifier_exists_fixedComparisonGamma
    {X : Type gregoryFirstWireX} [MeasurableSpace X] [StandardBorelSpace X]
    (g : X→ValueList) (mg : Measurable g) (h : Nonempty X) :
    ∃ C : HostBorelCoding X,∃ Z : FixedOriginalClassifierBank C g,
      FixedComparisonGammaCertificate Z.cH Z.L := by
  let : Nonempty X := h
  let C := HostBorelCoding.make X
  obtain ⟨bank⟩ := fixedOriginalClassifierBank_exists C g mg
  exact ⟨C,bank,fixedComparisonGamma_from_actual_one_baire_witness bank.cH bank.L⟩

/-- Narrowed original three-arm assembly: only the genuinely
different post-hull proper-pair Γ input remains exposed. Strict
replay of the upstream source graph is still independently needed. -/
theorem printed_firstJump_equivalences_from_actual_hull_and_proper_pair
    {X : Type gregoryFirstWireX} [MeasurableSpace X] [StandardBorelSpace X]
    (F : Setoid X) (mF : MeasurableSet {p : X×X | F.r p.1 p.2})
    (secondΓ : FixedHullProperGamma) :
    (BorelHostArrow injectiveFirstJumpSetoid F ↔
      PrintedInjectiveFirstJumpReduction F ∧ PrintedFirstJumpGroundPinned F) ∧
    ((PrintedInjectiveFirstJumpReduction F ∧ PrintedFirstJumpGroundPinned F) ↔
      PrintedFirstJumpInclusionAntichain F) :=
  printed_firstJump_equivalences_from_actual_Gamma_outputs F mF
    (fun g mg _red h=>originalClassifier_exists_fixedComparisonGamma
      ((Subtype.val : InjectiveFirstJumpList→ValueList) ∘ g)
      (measurable_subtype_coe.comp mg) h) secondΓ

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.fixedComparisonGamma_from_actual_one_baire_witness
#print axioms InvariantsUniversality.GregoryFragment.printed_firstJump_equivalences_from_actual_hull_and_proper_pair
