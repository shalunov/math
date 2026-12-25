import IUGregoryActualGammaOneBaireJointAcceptance
import IUGregoryCheckedRawOmegaPacketToOriginalModel
import IUGregoryActualGammaLiteralChartMarkedReceipts
import IUGregoryActualAnalyticGammaRawNumericChart

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical

/-- The all-Borel test hands the same decoded raw root to Relative's
actual Γ producer. Neither the old ground models or their truth
tables nor the printed literal σ are rebuilt with a new parser. -/
theorem actualGregoryOneBaireAcceptance_sound
    (index : ℕ→ForbiddenCylinder) (F : Set ForbiddenCylinder) (w : Baire)
    (ok : (actualAnalyticGammaCode index F,w)∈actualGregoryOneBaireAcceptance) :
    ∃ (D : Type) (R : RelationTape D),
      ¬Countable D ∧ RawSatisfies R (analyticCommitmentSentence F) := by
  let q := RawGregoryOuterWitness.decode w
  let sigma := analyticCommitmentSentence F
  have good : q.AcceptAt (fun a=>Formula.addressDigit a sigma) := ok.1
  have chart : ExactLiteralGammaRawAddressChart (E:=q.ambient.mem) q.ambient.nums ⟨0,sigma⟩ q.chart :=
    actual_numericGammaChart_exact_on_live_addresses ⟨0,sigma⟩ q.chart good.2.1.2
  exact uncountable_actual_sigma_from_checked_raw_packet q.ambient good.1.1 sigma [1,0]
    (analyticGamma_own_infinity_address F) q.chart chart q.parser q.lower q.upper
    q.lowerTruth q.upperTruth q.old good.1.2

/-- The candidate's physical input tree really belongs to the
well-founded part, not merely to an external bit tape. -/
theorem actualGregoryOneBaireAcceptance_input_tree_inWF
    (index : ℕ→ForbiddenCylinder) (F : Set ForbiddenCylinder) (w : Baire)
    (ok : (actualAnalyticGammaCode index F,w)∈actualGregoryOneBaireAcceptance) :
    Acc (RawGregoryOuterWitness.decode w).ambient.R ((RawGregoryOuterWitness.decode w).aux 0) :=
  ok.2.accessible ok.1.1.1.1

/-- The other literal sentence needs its own reflected Borel code
and its [0] Infinity child, on the same accepted raw chart. This
consumer never changes the original unary code or assumes the
analytic [1,0] descendant also works for the Borel sentence. -/
theorem RawGregoryOuterWitness.rawBorelGamma_sound
    (p : RawGregoryOuterWitness) (b : EnumerationTest)
    (good : p.AcceptAt (fun a=>Formula.addressDigit a (borelHullSentence b))) :
    ∃ (D : Type) (R : RelationTape D),
      ¬Countable D ∧ RawSatisfies R (borelHullSentence b) := by
  let sigma := borelHullSentence b
  have chart : ExactLiteralGammaRawAddressChart (E:=p.ambient.mem) p.ambient.nums ⟨0,sigma⟩ p.chart :=
    actual_numericGammaChart_exact_on_live_addresses ⟨0,sigma⟩ p.chart good.2.1.2
  exact uncountable_actual_sigma_from_checked_raw_packet p.ambient good.1.1 sigma [0]
    (borelGamma_own_infinity_address b) p.chart chart p.parser p.lower p.upper
    p.lowerTruth p.upperTruth p.old good.1.2

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.actualGregoryOneBaireAcceptance_sound
#print axioms InvariantsUniversality.GregoryFragment.RawGregoryOuterWitness.rawBorelGamma_sound
