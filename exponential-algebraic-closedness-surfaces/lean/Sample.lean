module
public import Annulus
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

namespace EndData
variable {ι : Type} [Fintype ι] [Nonempty ι] (E : EndData ι) {w t : ℂ}

def sliceAt (w : ℂ) (r : ℝ) := E.g ∘ chart w r

theorem point_rate (hw : shift w t ≠ 0) (hr : RegularDirection E.p (shift w t)) :
    Tendsto (fun r : ℝ => r^E.d * growth (E.sliceAt w r) t)
      (𝓝[>] 0) (𝓝 (envelope E.d E.a (shift w t))) ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ), E.sliceAt w r t ≠ 0 := by
  have h : Tendsto (fun r => (r,shift w t)) (𝓝[>] (0 : ℝ)) (toward (shift w t)) :=
    tendsto_id.prodMk tendsto_const_nhds
  obtain ⟨h₁,h₂⟩ := E.dominant hw hr
  exact ⟨h₁.comp h,h.eventually h₂⟩

theorem hole (hw : w ≠ 0) (hr : RegularDirection E.p w) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ z ∈ ball (0 : ℂ) 1, E.sliceAt w r z = 0 → -C ≤ Real.log ‖z‖ := by
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp (E.dominant hw hr).2
  have hu : Continuous (shift w) := by unfold shift; fun_prop
  have h0 : shift w 0 = w := by simp [shift]
  have hs : ∀ᶠ z in 𝓝 (0:ℂ), Q (shift w z) := (hu.tendsto 0).eventually (h0.symm ▸ hQ)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨|Real.log δ|,abs_nonneg _,?_⟩
  filter_upwards [hP] with r hr'
  intro z _ hz
  have he : δ ≤ ‖z‖ := by
    by_contra! he
    exact h hr' (hδ' (mem_ball_zero_iff.mpr he)) hz
  exact (neg_abs_le _).trans (Real.log_le_log hδ he)

theorem on_disks (hl : 5/4 < ‖w‖) (hu : ‖w‖ < 7/4) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), DifferentiableOn ℂ (E.sliceAt w r) (ball 0 3) ∧
      ∀ z ∈ ball (0:ℂ) 1, analyticOrderAt (E.sliceAt w r) z ≤ Fintype.card ι := by
  filter_upwards [E.uniform_order,self_mem_nhdsWithin] with r hr hp
  constructor
  · intro z hz
    have h := shift_mem hl hu (mem_ball_zero_iff.mp hz)
    have ha : AnalyticAt ℂ E.g (chart w r z) := (hr _ h).1
    exact (ha.comp (chart_reg hp (ring_ne h)).1).differentiableAt.differentiableWithinAt
  · intro z hz
    have h := shift_mem hl hu ((mem_ball_zero_iff.mp hz).trans (by norm_num : (1:ℝ) < 3))
    obtain ⟨ha,hb⟩ := chart_reg hp (ring_ne h)
    rw [sliceAt,analyticOrderAt_comp_of_deriv_ne_zero ha hb]
    exact (hr _ h).2

omit [Nonempty ι] in
theorem bound_rate (M : ℝ) :
    Tendsto (fun r : ℝ => r^E.d * E.boundAt M r) (𝓝[>] 0) (𝓝 M) := by
  have h : Tendsto (fun r : ℝ => r^E.d) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_pow E.pos.ne'] using h.pow E.d
  have h' := (h.mul_const (Real.log (Fintype.card ι))).add_const M
  rw [zero_mul,zero_add] at h'
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [boundAt,mul_add,mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')]

def excess (w t : ℂ) (M r : ℝ) :=
  let f := E.sliceAt w r
  growth f t + growth f (-t) - 2*growth f 0 -
    32*(E.boundAt M r - growth f 0 + 1)*‖t‖^2

theorem sample (M : ℝ) (hM : ∀ w ∈ ringSet, |envelope E.d E.a w| ≤ M) :
    ∃ w t : ℂ, 5/4 < ‖w‖ ∧ ‖w‖ < 7/4 ∧ ‖t‖ < 1/2 ∧
      RegularDirection E.p w ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
        E.sliceAt w r 0 ≠ 0 ∧ E.sliceAt w r t ≠ 0 ∧ E.sliceAt w r (-t) ≠ 0 ∧
          c ≤ r^E.d * E.excess w t M r := by
  obtain ⟨w,u,hl,hu,ht,h₀,h₁,h₂,hg⟩ :=
    choose_corner E.pos E.distinct E.phase E.sep (32*(2*M)*16^2)
  let t := 16*u
  have he : ‖t‖ = 16*‖u‖ := by simp [t]
  have ht' : ‖t‖ < 1/2 := by linarith
  have H (z : ℂ) (hz : ‖z‖ < 3) := ring_ne (shift_mem hl hu hz)
  have h0 : shift w 0 = w := by simp [shift]
  have h1 : shift w t = w+u := by unfold shift t; ring
  have h2 : shift w (-t) = w-u := by unfold shift t; ring
  obtain ⟨g₀,a₀⟩ := E.point_rate (H 0 (by simp)) (by rwa [h0])
  obtain ⟨g₁,a₁⟩ := E.point_rate (H t (by linarith)) (by rwa [h1])
  obtain ⟨g₂,a₂⟩ := E.point_rate (H (-t) (by rw [norm_neg]; linarith)) (by rwa [h2])
  rw [h0] at g₀
  rw [h1] at g₁
  rw [h2] at g₂
  let L := envelope E.d E.a (w+u) + envelope E.d E.a (w-u) -
    2*envelope E.d E.a w - 32*(M - envelope E.d E.a w)*‖t‖^2
  have hp : 0 < L := by
    have hh := abs_le.mp (hM w ⟨mem_closedBall_zero_iff.mpr (by linarith),show 1 ≤ ‖w‖ by linarith⟩)
    unfold L
    rw [he]
    linarith [mul_le_mul_of_nonneg_right hh.1 (sq_nonneg ‖u‖)]
  have hr : Tendsto (fun r : ℝ => r^E.d) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_pow E.pos.ne'] using h.pow E.d
  have hv : Tendsto (fun r : ℝ => r^E.d * E.excess w t M r) (𝓝[>] 0) (𝓝 L) := by
    have hv := (((g₁.add g₂).sub (g₀.const_mul 2)).sub
      (((((E.bound_rate M).sub g₀).add hr).const_mul 32).mul_const (‖t‖^2)))
    rw [add_zero] at hv
    apply hv.congr'
    filter_upwards with r
    unfold excess
    ring
  refine ⟨w,t,hl,hu,ht',h₀,L/2,by linarith,?_⟩
  filter_upwards [a₀,a₁,a₂,hv.eventually_const_lt (show L/2 < L by linarith)] with r h h' h'' ht''
  exact ⟨h,h',h'',ht''.le⟩
end EndData
end EAC.ResultI
end
