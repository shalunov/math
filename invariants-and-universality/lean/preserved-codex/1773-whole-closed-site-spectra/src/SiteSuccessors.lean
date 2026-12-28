import SiteCuts
import MBV.Singular

/-! Transfer strict site accumulation to the selected-successor test in
the public mixed product. Both inequalities at the cut are strict. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace ClosedSites
open Set Cardinal Ordinal Order Filter
open scoped Classical

open SparseSpectrum MixedBV
variable {κ : Cardinal.{u}} {i : Ordinal.{u}}

theorem successors (A : GroundScale κ 0) (S : Set (Index κ))
    (hi : i ≤ κ.ord.cof.ord) (hl : IsSuccLimit i) :
    BadCofinal A S (cutSize A.ν i) ↔ Reaches (position '' S) i := by
  constructor
  · intro h
    refine reaches_iff.mpr ⟨hl.pos,fun x hx => ?_⟩
    obtain ⟨j,e⟩ := coordinate (hx.trans_le hi)
    obtain ⟨k,hk,gt,lt⟩ := h _ ((next_below A hi hl j).mpr (e.trans_lt hx))
    refine ⟨_,⟨k,hk,rfl⟩,?_,(next_below A hi hl k).mp lt⟩
    rw [← e]
    apply position_mono
    by_contra! bad
    rcases bad.eq_or_lt with rfl|less
    · exact lt_irrefl _ gt
    · exact gt.not_ge ((le_succ _).trans
        ((gap_size A (position_mono less)).le.trans (le_succ _)))
  · intro h b hb
    obtain ⟨j,hj,lt⟩ := above_iff.mp hb
    obtain ⟨_,⟨k,hk,rfl⟩,gt,lo⟩ := (reaches_iff.mp h).2 _ hj
    exact ⟨k,hk,lt.trans_le ((le_succ _).trans ((le_succ _).trans
      ((gap_size A gt).le.trans (le_succ _)))),(next_below A hi hl k).mpr lo⟩

theorem end_limit (hκ : κ.IsSingular) : IsSuccLimit κ.ord.cof.ord :=
  Cardinal.isSuccLimit_ord (Ordinal.aleph0_le_cof_iff.mpr
    (Ordinal.one_lt_cof_iff.mpr (Cardinal.isSuccLimit_ord hκ.aleph0_le)))

end ClosedSites
end
