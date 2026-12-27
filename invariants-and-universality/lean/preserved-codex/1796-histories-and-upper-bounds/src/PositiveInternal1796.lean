import RealPositiveHost1796
import PositiveGroups1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground

/-- All the positive GCH host assertions on the same arbitrary model.
    Obtaining the model, and the other side of consistency, are separate. -/
theorem positive_17_9_6 (M : ZFCModel.{0}) (gch : M.GCH) :
    M.Next M.omega M.omegaOne ∧ M.IsAleph M.omegaOne M.K ∧
    UniversalMetric M (fun _ => True) ∧ UniversalMetric M Abelian ∧
    UniversalAbelianTopological M ∧
    (∀ W, WordSystem M W → UniversalMetric M (fun G => Satisfies G W)) ∧
    PositiveBanach M := by
  obtain ⟨u,v,a,b,c,d⟩ := positive_groups M gch
  exact ⟨u,v,a,b,c,d,positive_real_banach M gch⟩

end IU1796.History
