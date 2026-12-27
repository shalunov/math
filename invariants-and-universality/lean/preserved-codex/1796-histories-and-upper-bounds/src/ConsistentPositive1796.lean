import PositiveInternal1796
import ConstructibleGCH16410

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground

/-- Model-existence consistency for all the positive assertions simultaneously. -/
theorem consistent_positive_17_9_6 (h : IU16410.ConZFC) :
    IU16410.Consistent (fun M => M.GCH ∧
      M.Next M.omega M.omegaOne ∧ M.IsAleph M.omegaOne M.K ∧
      UniversalMetric M (fun _ => True) ∧ UniversalMetric M Abelian ∧
      UniversalAbelianTopological M ∧
      (∀ W, WordSystem M W → UniversalMetric M (fun G => Satisfies G W)) ∧
      PositiveBanach M) := by
  obtain ⟨M,gch⟩ := IU16410.conZFC_to_consistent_gch h
  exact ⟨M,gch,positive_17_9_6 M gch⟩

end IU1796.History
