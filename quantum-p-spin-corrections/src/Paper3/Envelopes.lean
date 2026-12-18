module

public import Paper3.TransferDistinct
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset
namespace Paper3.Distinct
open Interp Thermo
variable {n p : ℕ} {L Γ : ℝ}

theorem envelopes (p : ℕ) (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    liminf (fun n => pressure n p L Γ) atTop = lower L Γ p ∧
    limsup (fun n => pressure n p L Γ) atTop = upper L Γ p := by
  let f (n : ℕ) := Paper3.pressure n p L Γ
  let g (n : ℕ) := pressure n p L Γ
  have h : g ≤ᶠ[atTop] f := (eventually_gt_atTop 0).mono fun _ hn =>
    sub_nonneg.mp (finite_difference hn p hL hΓ).1
  have ht := difference_zero p hL hΓ
  obtain ⟨hu,hl⟩ := pressure_bounds p hL hΓ
  have hg : IsBoundedUnder (· ≤ ·) atTop g := by
    obtain ⟨b,hb⟩ := hu
    refine ⟨b,eventually_map.mpr ?_⟩
    exact (h.and (eventually_map.mp hb)).mono fun _ hh => hh.1.trans hh.2
  have hh : IsBoundedUnder (· ≥ ·) atTop g := by
    obtain ⟨b,hb⟩ := hl
    refine ⟨b-1,eventually_map.mpr ?_⟩
    filter_upwards [eventually_map.mp hb,ht.eventually_lt_const zero_lt_one] with n hn hd
    change b ≤ Paper3.pressure n p L Γ at hn
    change b-1 ≤ pressure n p L Γ
    linarith
  refine ⟨(liminf_le_liminf h hh hu.isCoboundedUnder_ge).antisymm ?_,
    (limsup_le_limsup h hh.isCoboundedUnder_le hu).antisymm ?_⟩
  · apply le_of_forall_pos_le_add
    intro ε hε
    rw [← sub_le_iff_le_add]
    apply le_liminf_of_le hg.isCoboundedUnder_ge
    filter_upwards [eventually_lt_of_lt_liminf
      (show lower L Γ p - ε/2 < lower L Γ p by linarith) hl,
      ht.eventually_lt_const (by positivity : 0 < ε/2)] with n hn hd
    change lower L Γ p - ε ≤ pressure n p L Γ
    linarith
  · apply le_of_forall_pos_le_add
    intro ε hε
    apply limsup_le_of_le hl.isCoboundedUnder_le
    filter_upwards [eventually_lt_of_limsup_lt
      (show limsup g atTop < limsup g atTop + ε/2 by linarith) hg,
      ht.eventually_lt_const (by positivity : 0 < ε/2)] with n hn hd
    change f n ≤ limsup g atTop + ε
    change f n - g n < ε/2 at hd
    linarith
end Paper3.Distinct
