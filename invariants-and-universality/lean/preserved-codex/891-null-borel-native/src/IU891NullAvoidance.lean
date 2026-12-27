import IU891NullBudget

/-! The native tape avoids the given null set of characteristic graphs. -/
open IU823FO (Model)
open IU862.Native.Bridge (bits encode)
open IU.SmallTests (NullBorel)
noncomputable section
namespace IU891.Timed
universe u
attribute [local instance] structureOf
set_option autoImplicit false
open NullTransfer

theorem null_borel_to_native (M : Model.{u}) (ad : IU823FO.AD M) (μ : M.obj)
    (hm : IU822Internal.fairCoin μ) (e : M.obj)
    (he : NullBorel μ e (bits M) M.omega) :
    IU881.Fair M (fun z => ¬ M.mem (encode z) e) := by
  intro k
  obtain ⟨U,op,sub,bound⟩ := null_open ad hm he (weight_positive k)
  exact ⟨tags U,tags_budget ad hm op bound,
    fun z hz => open_hit op (sub (encode z) (Classical.byContradiction hz))⟩

end IU891.Timed
