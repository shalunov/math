module
public import Pole12
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial
namespace EAC.ResultI.Count.HP.Path.RealSigns
open scoped Classical
variable {p q : ℝ[X]} {n a : ℝ}

def stair (s : Finset ℝ) (q : ℝ[X]) (x : ℝ) :=
  ∑ y ∈ s, sgn (q.eval y) * sgn (x-y)

theorem stair_flat (s : Finset ℝ) (q : ℝ[X]) (ha : a ∉ s) :
    Near (stair s q) a (stair s q a) := by
  have h : ∀ᶠ x in 𝓝[≠] a, ∀ y ∈ s, sgn (x-y) = sgn (a-y) := by
    apply (eventually_all_finset s).mpr
    intro y hy
    exact sign_limit (((continuous_id'.tendsto a).sub_const y).mono_left nhdsWithin_le_nhds)
      (sub_ne_zero.mpr (fun e => ha (e.symm ▸ hy)))
  filter_upwards [h] with x hx
  exact Finset.sum_congr rfl fun y hy => congrArg (_ * ·) (hx y hy)

theorem stair_cancel {s : Finset ℝ} (hp : p ≠ 0) (hs : ∀ y, y ∈ s ↔ p.IsRoot y)
    {F : ℝ → ℝ} (h : Flow (ratio (derivative p * q) p) F a) :
    Flat (fun x => stair s q x - F x) a := by
  by_cases e : a ∈ s
  · obtain ⟨k,hk⟩ := root_flow hp ((hs a).mp e) h
    refine ⟨stair (s.erase a) q a + k,?_⟩
    filter_upwards [stair_flat (s.erase a) q (Finset.notMem_erase a s),hk] with x hx hx'
    rw [stair,← Finset.sum_erase_add _ _ e,add_sub_assoc,hx',← hx]
    rfl
  have hn : p.eval a ≠ 0 := fun z => e ((hs a).mpr z)
  obtain ⟨k,hk⟩ := h.finite
    ((((derivative p * q).continuous.tendsto a).div (p.continuous.tendsto a) hn).mono_left
      nhdsWithin_le_nhds)
  refine ⟨stair s q a - k,?_⟩
  filter_upwards [stair_flat s q e,hk] with x hx hx'
  rw [hx,hx']

theorem stair_left (s : Finset ℝ) (q : ℝ[X]) :
    ∀ᶠ x in atBot, stair s q x = -(∑ y ∈ s, sgn (q.eval y)) := by
  have h : ∀ᶠ x in atBot, ∀ y ∈ s, x < y :=
    (eventually_all_finset s).mpr fun y _ => eventually_lt_atBot y
  filter_upwards [h] with x hx
  rw [stair,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  have lt := sub_neg.mpr (hx y hy)
  simp [sgn,lt,lt.not_gt]

theorem stair_right (s : Finset ℝ) (q : ℝ[X]) :
    ∀ᶠ x in atTop, stair s q x = ∑ y ∈ s, sgn (q.eval y) := by
  have h : ∀ᶠ x in atTop, ∀ y ∈ s, y < x :=
    (eventually_all_finset s).mpr fun y _ => eventually_gt_atTop y
  filter_upwards [h] with x hx
  apply Finset.sum_congr rfl
  intro y hy
  simp [sgn,sub_pos.mpr (hx y hy)]

/-- The index equals a sum over a set of roots. Each distinct root contributes
    once, irrespective of its positive multiplicity. -/
theorem tally {s : Finset ℝ} (hp : p ≠ 0) (hs : ∀ y, y ∈ s ↔ p.IsRoot y)
    (h : Index (ratio (derivative p * q) p) n) :
    n = ∑ y ∈ s, sgn (q.eval y) := by
  obtain ⟨F,l,r,hl,hr,e,H⟩ := h
  have hc (a : ℝ) := stair_cancel hp hs (H a)
  have he : -(∑ y ∈ s, sgn (q.eval y)) - l = (∑ y ∈ s, sgn (q.eval y)) - r := by
    apply flat_ends hc
    · filter_upwards [stair_left s q,hl] with x hx hy
      rw [hx,hy]
    filter_upwards [stair_right s q,hr] with x hx hy
    rw [hx,hy]
  linarith
end EAC.ResultI.Count.HP.Path.RealSigns
end
