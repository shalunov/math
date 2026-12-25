import IUPrinted15127ActualD8SingleHornInternalOneIntervalLower
import IUPrinted15127UnchangedGroupIdentities
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic.NormNum

/-! Original §15.12.7. Both actual finite arms and the attained exact
internal host number are joined. The latter is conditional on precisely
the numerical/one-interval data available in the printed forcing model;
this file does not construct that forcing model. -/

open scoped Cardinal

namespace InvariantsUniversality.OneHornD8

open IU.Root.Ch17.JointGroups

universe u
noncomputable section

theorem actualD8_single_Horn_exact_internal_host_number_in_printed_model
    {κ ν : Cardinal.{u}} (hκ : κ.IsRegular)
    (huc : Cardinal.aleph0<κ) (hν : Cardinal.aleph0≤ν)
    (hνκ : ν<κ) (hlarge : κ<2^ν) (L : IntervalLadderSystem κ ν)
    (hPower : (2:Cardinal.{u})^ν=2^κ) :
    IsLeast (ActualD8HornHostCosts κ) (2^κ) := by
  have hLower (n : Cardinal.{u}) (hn : n∈ActualD8HornHostCosts κ) : 2^κ≤n := by
    obtain ⟨J,H,hJ,hH⟩ := hn
    have h := actualD8_single_Horn_one_interval_lower hκ huc hν hνκ hlarge L H hH
    exact hPower ▸ h.trans_eq hJ
  obtain ⟨n,hn,hle⟩ := actualD8Presentation_cost_exists_le κ huc.le
  have he : n=2^κ := le_antisymm hle (hLower n hn)
  exact ⟨he ▸ hn,fun n hn=>hLower n hn⟩

/-- Literal printed §15.12.7 (uni:mb:one-horn) at the data of the
indicated model: D₈ satisfies σ, its order-32 central product does not,
and the internal universe number of V(D₈)+σ is exactly 2^κ. -/
theorem printed_15_12_7_exact_one_Horn_D8_from_original_model_data
    {κ ν : Cardinal.{u}} (hκ : κ.IsRegular)
    (huc : Cardinal.aleph0<κ) (hν : Cardinal.aleph0≤ν)
    (hνκ : ν<κ) (hlarge : κ<2^ν) (L : IntervalLadderSystem κ ν)
    (hPower : (2:Cardinal.{u})^ν=2^κ) :
    SatisfiesActualElevenMaskHorn ActualD8 ∧
    Nat.card ActualD8CentralProduct=32 ∧
    (∃ F : OriginalMaskFrame ActualD8CentralProduct,F.Antecedent ∧ ¬ F.Conclusion) ∧
    IsLeast (ActualD8HornHostCosts κ) (2^κ) :=
  ⟨actualD8_satisfies_original_eleven_mask_Horn,actualD8_central_product_order,
    actualD8_central_product_violates_original_eleven_mask_Horn,
    actualD8_single_Horn_exact_internal_host_number_in_printed_model hκ huc hν hνκ hlarge L hPower⟩

/-- Literal numerical specialization from `uni:model`:
κ=2^ℵ₀=ℵ₂, ν=ℵ₁, and both exponentials equal ℵ₃.
The square decoder is not needed for this lower/upper transfer. -/
theorem printed_15_12_7_exact_aleph_three_from_indicated_model
    (_hContinuum : (2:Cardinal.{u})^Cardinal.aleph0 = ℵ_ (2:Ordinal.{u}))
    (hPower1 : (2:Cardinal.{u})^(ℵ_ (1:Ordinal.{u})) = ℵ_ (3:Ordinal.{u}))
    (hPower2 : (2:Cardinal.{u})^(ℵ_ (2:Ordinal.{u})) = ℵ_ (3:Ordinal.{u}))
    (L : IntervalLadderSystem (ℵ_ (2:Ordinal.{u})) (ℵ_ (1:Ordinal.{u}))) :
    SatisfiesActualElevenMaskHorn ActualD8 ∧
    Nat.card ActualD8CentralProduct=32 ∧
    (∃ F : OriginalMaskFrame ActualD8CentralProduct,F.Antecedent ∧ ¬ F.Conclusion) ∧
    IsLeast (ActualD8HornHostCosts (ℵ_ (2:Ordinal.{u}))) (ℵ_ (3:Ordinal.{u})) := by
  have hR : (ℵ_ (2:Ordinal.{u})).IsRegular := by
    simpa only [one_add_one_eq_two] using Cardinal.isRegular_aleph_add_one (1:Ordinal.{u})
  have h0 : Cardinal.aleph0 < ℵ_ (2:Ordinal.{u}) := by
    rw [← Cardinal.aleph_zero,Cardinal.aleph_lt_aleph]
    norm_num
  have h12 : ℵ_ (1:Ordinal.{u}) < ℵ_ (2:Ordinal.{u}) := by
    rw [Cardinal.aleph_lt_aleph]
    norm_num
  have h23 : ℵ_ (2:Ordinal.{u}) < (2:Cardinal.{u})^(ℵ_ (1:Ordinal.{u})) := by
    rw [hPower1,Cardinal.aleph_lt_aleph]
    change (↑(2:ℕ) : Ordinal.{u}) < ↑(3:ℕ)
    exact Nat.cast_lt.mpr (by decide)
  have t := printed_15_12_7_exact_one_Horn_D8_from_original_model_data hR h0
    (Cardinal.aleph0_le_aleph _) h12 h23 L (hPower1.trans hPower2.symm)
  rw [hPower2] at t
  exact t

end
end InvariantsUniversality.OneHornD8

#print axioms InvariantsUniversality.OneHornD8.printed_15_12_7_exact_one_Horn_D8_from_original_model_data
