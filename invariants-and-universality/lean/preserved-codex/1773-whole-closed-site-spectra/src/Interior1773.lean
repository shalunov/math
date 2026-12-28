import SiteCuts

/-! Double-successor suprema at nonzero limits, strict interior gaps,
and separation of distinct cuts including the terminal one. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
noncomputable section
universe u

namespace ClosedSites
open Set Cardinal Ordinal Order SparseSpectrum
variable {κ : Cardinal.{u}} {i t : Ordinal.{u}}

theorem double_below (A : GroundScale κ 0) (hi : i ≤ κ.ord.cof.ord)
    (hl : IsSuccLimit i) (j : Index κ) :
    succ (succ (A.ν j)) < cutSize A.ν i ↔ position j < i := by
  refine ⟨fun h => (next_below A hi hl j).mp ((le_succ _).trans_lt h),fun h => ?_⟩
  obtain ⟨k,e⟩ := coordinate ((hl.succ_lt h).trans_le hi)
  exact above_iff.mpr ⟨k,e.trans_lt (hl.succ_lt h),
    gap_size A ((lt_succ _).trans_eq e.symm)⟩

theorem double_sup (A : GroundScale κ 0) (hi : i ≤ κ.ord.cof.ord)
    (hl : IsSuccLimit i) :
    (⨆ j : {j : Index κ // position j < i}, succ (succ (A.ν j.val))) = cutSize A.ν i := by
  refine le_antisymm (ciSup_le' fun j => ((double_below A hi hl j.val).mpr j.property).le)
    (ciSup_le' fun j => ?_)
  exact ((le_succ _).trans (le_succ _)).trans (le_ciSup Cardinal.bddAbove_of_small j)

theorem interior (A : GroundScale κ 0) (k : Index κ) (hl : IsSuccLimit (position k)) :
    succ (cutSize A.ν (position k)) < A.ν k := by
  obtain ⟨j,_,hj⟩ := first_exists (position_bound k).le hl
  have more (a : Iio k) : ∃ b : Iio k, a.val < b.val := by
    have h := hl.succ_lt (position_mono a.property)
    obtain ⟨b,e⟩ := coordinate (h.trans (position_bound k))
    exact ⟨⟨b,position_mono.lt_iff_lt.mp (e.trans_lt h)⟩,
      position_mono.lt_iff_lt.mp ((lt_succ _).trans_eq e.symm)⟩
  have H := A.spacing.2 k ⟨⟨j,position_mono.lt_iff_lt.mp hj⟩⟩ more
  rw [agrees]
  refine lt_of_le_of_lt (Order.succ_le_succ (ciSup_le' fun a => ?_)) H
  exact ((le_succ _).trans (le_succ _)).trans (le_ciSup Cardinal.bddAbove_of_small a)

theorem cut_separation (A : GroundScale κ 0) (hl : IsSuccLimit i) (h : i < t)
    (ht : t ≤ κ.ord.cof.ord) :
    succ (cutSize A.ν i) < cutSize A.ν t := by
  obtain ⟨k,e⟩ := coordinate (h.trans_le ht)
  subst i
  exact (interior A k hl).trans_le (to_cutSize h)

end ClosedSites
end
