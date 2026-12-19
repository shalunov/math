module
public import Counting
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

/-- A local lower bound for the number of distinct zeros. It requires only
a boundary bound and three interior evaluations, with a zero-free
neighborhood of the center. The multiplicity bound is on the open unit disk. -/
theorem zero_count {t : ℂ} {B C : ℝ} {m : ℕ} {f : ℂ → ℂ}
    (ht : ‖t‖ < 1/2) (hc : 0 ≤ C)
    (hd : DifferentiableOn ℂ f (ball 0 3))
    (hB : ∀ z : ℂ, ‖z‖ = 2 → ‖f z‖ ≤ Real.exp B)
    (h0 : f 0 ≠ 0) (hp : f t ≠ 0) (hm : f (-t) ≠ 0)
    (hz : ∀ a ∈ ball (0 : ℂ) 1, f a = 0 → -C ≤ Real.log ‖a‖)
    (hf : ∀ a ∈ ball (0 : ℂ) 1, analyticOrderAt f a ≤ m)
    (hm' : 0 < m) :
    ∃ s : Finset ℂ, (∀ a ∈ s, a ∈ ball (0 : ℂ) 1 ∧ f a = 0) ∧
      growth f t + growth f (-t) - 2 * growth f 0 -
        32 * (B - growth f 0 + 1) * ‖t‖^2 ≤ (2+2*C)*m*s.card := by
  classical
  let S := {a ∈ ball (0 : ℂ) 1 | f a = 0}
  by_cases hfin : S.Finite
  · let s := hfin.toFinset
    have hh (a : ℂ) (ha : a ∈ s) : a ∈ ball (0 : ℂ) 1 ∧ f a = 0 :=
      hfin.mem_toFinset.mp ha
    have hi (a : ℂ) (ha : a ∈ s) : analyticOrderAt f a ≤ m := hf a (hh a ha).1
    have hn : ∑ a ∈ s, analyticOrderNatAt f a ≤ s.card * m := by
      refine (Finset.sum_le_sum (g := fun _ => m) fun a ha => ?_).trans (by simp)
      simpa [analyticOrderNatAt] using ENat.toNat_le_toNat (hi a ha) (by simp)
    have hv := variation ht hc s
      (fun a ha => ⟨mem_ball_zero_iff.mp (hh a ha).1,hz a (hh a ha).1 (hh a ha).2⟩)
      _ f hd hB h0 hp hm (fun _ ha h => hfin.mem_toFinset.mpr ⟨ha,h⟩)
      (fun a ha => ne_top_of_le_ne_top (by simp) (hi a ha)) hn
    refine ⟨s,hh,?_⟩
    push_cast at hv
    linarith
  · let D := growth f t + growth f (-t) - 2 * growth f 0 -
        32 * (B - growth f 0 + 1) * ‖t‖^2
    have pos : 0 < (2+2*C)*(m:ℝ) := by positivity
    obtain ⟨n,hn⟩ := exists_nat_gt (D / ((2+2*C)*m))
    obtain ⟨s,hs,he⟩ := Set.Infinite.exists_subset_card_eq hfin n
    refine ⟨s,fun _ h => hs h,?_⟩
    rw [he,mul_comm ((2+2*C)*_)]
    exact ((div_lt_iff₀ pos).mp hn).le
end EAC.ResultI
end
