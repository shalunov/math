import B2FinalWorld
import UpperRankWoodin
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large

/-- The upper bound uses the internal inaccessible cut. The code of
the sharp-producing data has to live over that very membership model. -/
theorem rank_run [Countable V.obj] {δ κ : V.obj} (w : Woodin V δ)
    (a : Inaccessible V κ) (b : V.mem δ κ) (l : levels V κ H)
    (s : hasMarkedTails (rankModel a l)) :
    let d : (rankModel a l).obj := ⟨δ,l.ordinals a.1.1 (at_top _ _) _ b⟩
    Woodin (rankModel a l) d ∧ testedExtension (rankModel a l) d := by
  intro d
  have ij : Function.Injective (fun x : (rankModel a l).obj => x.val) := Subtype.val_injective
  have : Countable (rankModel a l).obj := ij.countable
  have t := woodin_in_actual_rank a l b w
  exact ⟨t,two_stage_alternative t s⟩

theorem rank_run_with_levels [Countable V.obj] {δ κ : V.obj} (w : Woodin V δ)
    (a : Inaccessible V κ) (b : V.mem δ κ) :
    ∃ H, ∃ l : levels V κ H,
      let d : (rankModel a l).obj := ⟨δ,l.ordinals a.1.1 (at_top _ _) _ b⟩
      Woodin (rankModel a l) d ∧ (hasMarkedTails (rankModel a l) →
        testedExtension (rankModel a l) d) := by
  obtain ⟨H,l⟩ := levels.exists_of_ordinal a.1.1
  exact ⟨H,l,woodin_in_actual_rank a l b w,fun s => (rank_run w a b l s).2⟩

end IU13B2.Dyadic.InternalTree.Loom
