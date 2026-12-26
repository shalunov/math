import MBV.Factors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

variable {κ θ : Cardinal.{u}} {A : GroundScale κ θ}

/-- For an exponent e, stop at the first closure cardinal above e.
The earlier product has size at most (e⁺⁺)⁺, also when the cut is a
nonzero limit. The bound is uniform in the later successor base. -/
theorem head_for_exponent (d : ∀ i, Factor (A.ν i))
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    {e : Cardinal.{u}} (he : ℵ₀ ≤ e) (hek : e < κ) :
    ∃ i, e < A.ν i ∧ #((j : Iio i) → (d j).carrier) ≤ succ (succ (succ e)) := by
  have ex := A.cofinal e hek
  let i := wellFounded_lt.min (fun j : Index κ => e < A.ν j) ex
  have before (j : Iio i) : A.ν j ≤ e := by
    apply le_of_not_gt
    intro h
    exact wellFounded_lt.not_lt_min {t : Index κ | e < A.ν t}
      (show j.val ∈ {t : Index κ | e < A.ν t} from h) j.property
  refine ⟨i,wellFounded_lt.prop_min ex,?_⟩
  have h2 := (he.trans (le_succ _)).trans (le_succ _)
  by_cases h : Nonempty (Iio i)
  · obtain ⟨j⟩ := h
    have hi : #(Iio i) ≤ κ.ord.cof := (mk_subtype_le _).trans_eq (mk_ord_toType _)
    have hw := hi.trans ((A.width j).le.trans (before j))
    exact card_pi_le_succ (fun j : Iio i => (d j).carrier) h2 (gch _ h2)
      ((hw.trans (le_succ _)).trans (le_succ _))
      (fun k => (d k).size.trans_le (succ_le_succ (succ_le_succ (before k))))
  · have : IsEmpty (Iio i) := not_nonempty_iff.mp h
    exact (mk_eq_one _).trans_le (one_lt_aleph0.le.trans (h2.trans (le_succ _)))

#print axioms head_for_exponent
end MixedBV
