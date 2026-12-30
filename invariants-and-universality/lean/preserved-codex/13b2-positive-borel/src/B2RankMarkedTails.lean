import B2ColumnCutGood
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
variable {κ : V.obj}
variable (h : Inaccessible V κ) (v : levels V κ H)
local notation "W₁" => rankModel h v

theorem sizeKappaGood.rank_tails (u : sizeKappaGood V κ) : hasMarkedTails W₁ := by
  intro B γ o a
  obtain ⟨J,c⟩ := u.tall h v B γ o a
  exact ⟨J,c.ground⟩

theorem sizeKappaGood.rank_inputs (u : sizeKappaGood V κ)
    {δ : V.obj} (w : Woodin V δ) (d : V.mem δ κ) :
    Woodin W₁ (⟨δ,v.ordinals h.1.1 (at_top _ _) _ d⟩ : (W₁).obj) ∧
      hasMarkedTails W₁ :=
  ⟨woodin_in_actual_rank h v d w,u.rank_tails h v⟩

end IU13B2.Dyadic.InternalTree.Loom
