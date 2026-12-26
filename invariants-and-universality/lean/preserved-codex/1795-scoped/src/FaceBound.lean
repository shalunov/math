import FaceTransport
import Mathlib.Data.Fintype.Pi

/-! The lower bound already forces the guest size parameter to be infinite.
This avoids an extra hypothesis about the fate of a ground model cardinal. -/
namespace IU179
universe u
open Cardinal IU1631 InvariantsUniversality.MissingColors
variable {κ θ : Cardinal.{u}}

theorem FaceLower.infiniteBound (h : FaceLower κ θ) (hc : κ = 𝔠) : ℵ₀ ≤ θ := by
  classical
  have hk : ℵ₀ ≤ κ := hc.symm ▸ aleph0_le_continuum
  by_contra! hfin
  obtain ⟨S,X,hS,hs,hnum⟩ := h 2 le_rfl
  obtain ⟨e⟩ := mk_eq_nat_iff.mp hS
  let _ := Fintype.ofEquiv _ e.symm
  let _ : Nontrivial S := e.nontrivial
  let _ (i : S) : Finite (X i) := lt_aleph0_iff_finite.mp ((hs i).trans_lt hfin)
  let _ (i : S) := Fintype.ofFinite (X i)
  let J := IU1794.Tuple X → Color κ
  have hJ : #J ≤ κ := by
    rw [show #J = κ ^ (Fintype.card (IU1794.Tuple X)) by
      rw [show J = (IU1794.Tuple X → Color κ) from rfl, mk_arrow, mk_ord_toType,
        lift_id, mk_fintype, lift_natCast, power_natCast]]
    exact power_nat_le hk
  have hu : UsedProjectionsAtMost (IU1794.dropFace X) κ :=
    fun _ => mk_range_le.trans ((lt_aleph0_of_finite _).le.trans hk)
  choose D hD using fun a : J => every_target_individually_readable hk (IU1794.joint X) hu a
  exact (cantor κ).not_ge ((hnum J D (fun a => ⟨a,hD a⟩)).trans hJ)

end IU179
#print axioms IU179.FaceLower.infiniteBound
