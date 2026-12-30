import B2RunAnalysis
import B2RankRun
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

/-- Model-existence reduction for any designated binary witness formula.
This is a case analysis, leaving both the canonical witness and winner
production to be proved. -/
theorem countable_run_analysis (θ : SilverLanguage.Formula (Fin 2))
    (s : IU16410.Consistent (fun V => (∃ δ, Woodin V δ) ∧ silverHolds V (silverEvery θ))) :
    ∃ V : ZFCModel.{0}, Countable V.obj ∧ silverHolds V (silverEvery θ) ∧
      ∃ δ, Woodin V δ ∧ transferCases V δ θ := by
  obtain ⟨V,b,a⟩ := s
  obtain ⟨δ,h⟩ := countable_woodin b
  have c : Countable (Cross.hull V).obj := Cross.small_hull V
  have t := (silver_hull V _).mpr a
  exact ⟨_,c,t,δ,h,run_analysis h t⟩

theorem cut_run_analysis [Countable V.obj] {δ κ : V.obj}
    (w : Woodin V δ) (a : Inaccessible V κ) (b : V.mem δ κ)
    (θ : SilverLanguage.Formula (Fin 2)) :
    ∃ H, ∃ l : levels V κ H,
      let d : (rankModel a l).obj := ⟨δ,l.ordinals a.1.1 (at_top _ _) _ b⟩
      Woodin (rankModel a l) d ∧ (silverHolds (rankModel a l) (silverEvery θ) →
        transferCases (rankModel a l) d θ) := by
  obtain ⟨H,l⟩ := levels.exists_of_ordinal a.1.1
  have ij : Function.Injective (fun x : (rankModel a l).obj => x.val) := Subtype.val_injective
  have : Countable (rankModel a l).obj := ij.countable
  have u := woodin_in_actual_rank a l b w
  exact ⟨H,l,u,fun v => run_analysis u v⟩

end IU13B2.Dyadic.InternalTree.Loom
