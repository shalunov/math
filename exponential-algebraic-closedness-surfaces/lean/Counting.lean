module
public import Variation
public import Mathlib.Analysis.Analytic.Order
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

def growth (f : ℂ → ℂ) (t : ℂ) := Real.log ‖f t‖

theorem flat_variation {f : ℂ → ℂ} {t : ℂ} {B : ℝ}
    (ht : ‖t‖ < 1/2) (hd : DifferentiableOn ℂ f (ball 0 3))
    (hB : ∀ z : ℂ, ‖z‖ = 2 → ‖f z‖ ≤ Real.exp B)
    (hn : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0) :
    growth f t + growth f (-t) - 2 * growth f 0 ≤
      32 * (B - growth f 0 + 1) * ‖t‖^2 := by
  have h (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : growth f z ≤ B := by
    apply (Real.log_le_iff_le_exp (norm_pos_iff.mpr (hn z hz))).mpr
    have h2 : closure (ball (0 : ℂ) 2) ⊆ ball 0 3 := by
      rw [closure_ball _ (by norm_num : (2:ℝ) ≠ 0)]
      exact closedBall_subset_ball (by norm_num)
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hd.mono h2).diffContOnCl ?_ (subset_closure (ball_subset_ball (by norm_num) hz))
    intro w hw
    rw [frontier_ball _ (by norm_num : (2:ℝ) ≠ 0),mem_sphere_zero_iff_norm] at hw
    exact hB w hw
  obtain ⟨F,hF,h0,he⟩ := primitive_log (hd.mono (ball_subset_ball (by norm_num))) hn
  have hM : 0 < B - growth f 0 + 1 := by linarith [h 0 (mem_ball_self one_pos)]
  have hu (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : (F z).re ≤ B - growth f 0 + 1 := by
    rw [he z hz]
    unfold growth at *
    linarith [h z hz]
  have hw := second_difference hM hF h0 hu ht
  rw [he t (mem_ball_zero_iff.mpr (by linarith)),
      he (-t) (mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith))] at hw
  unfold growth at *
  linarith

/-- Removing a zero strictly decreases the sum of orders,
even when the center of division is a multiple zero. -/
theorem drop_order {f g : ℂ → ℂ} {a : ℂ} {s : Finset ℂ} (ha : a ∈ s)
    (hg : ∀ z ∈ s, AnalyticAt ℂ g z)
    (he : f = (fun z => z-a) * g)
    (hf : ∀ z ∈ s, analyticOrderAt f z ≠ ⊤) :
    (∀ z ∈ s, analyticOrderAt g z ≠ ⊤) ∧
      (∑ z ∈ s, analyticOrderNatAt g z) < ∑ z ∈ s, analyticOrderNatAt f z := by
  have eq (z : ℂ) (hz : z ∈ s) :
      analyticOrderAt f z = analyticOrderAt (· - a) z + analyticOrderAt g z := by
    rw [he,analyticOrderAt_mul (by fun_prop) (hg z hz)]
  have hn (z : ℂ) (hz : z ∈ s) : analyticOrderAt g z ≠ ⊤ := by
    intro h
    apply hf z hz
    rw [eq z hz,h,add_top]
  refine ⟨hn,Finset.sum_lt_sum ?_ ⟨a,ha,?_⟩⟩
  · intro z hz
    exact ENat.toNat_le_toNat (by rw [eq z hz]; exact le_add_self) (hf z hz)
  · unfold analyticOrderNatAt
    rw [eq a ha,analyticOrderAt_id_sub_const_self,ENat.toNat_add (by simp) (hn a ha)]
    simp

theorem variation {t : ℂ} {B C : ℝ} (ht : ‖t‖ < 1/2) (hc : 0 ≤ C)
    (s : Finset ℂ) (hs : ∀ a ∈ s, ‖a‖ < 1 ∧ -C ≤ Real.log ‖a‖)
    (N : ℕ) (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f (ball 0 3))
    (hB : ∀ z : ℂ, ‖z‖ = 2 → ‖f z‖ ≤ Real.exp B)
    (h0 : f 0 ≠ 0) (hp : f t ≠ 0) (hm : f (-t) ≠ 0)
    (hz : ∀ z ∈ ball (0 : ℂ) 1, f z = 0 → z ∈ s)
    (hf : ∀ z ∈ s, analyticOrderAt f z ≠ ⊤)
    (hN : ∑ z ∈ s, analyticOrderNatAt f z ≤ N) :
    growth f t + growth f (-t) - 2 * growth f 0 ≤
      32 * (B - growth f 0 + 1) * ‖t‖^2 + (2+2*C)*N := by
  generalize heN : N = n at *
  clear heN N
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases he : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0
    · exact (flat_variation ht hd hB he).trans (le_add_of_nonneg_right (by positivity))
    push Not at he
    obtain ⟨a,ha,he⟩ := he
    have has := hz a ha he
    let g := dslope f a
    have eg : f = (fun z => z-a) * g := by
      funext z
      simpa [smul_eq_mul,he,g] using (sub_smul_dslope f a z).symm
    have h3 : ball (0 : ℂ) 1 ⊆ ball 0 3 := ball_subset_ball (by norm_num)
    have hg : DifferentiableOn ℂ g (ball 0 3) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (h3 ha))).mpr hd
    obtain ⟨hng,hlt⟩ := drop_order has
      (fun z h => hg.analyticAt (isOpen_ball.mem_nhds (h3 (mem_ball_zero_iff.mpr (hs z h).1)))) eg hf
    have hlt' := hlt.trans_le hN
    cases n with
    | zero => omega
    | succ m =>
      have hga (z : ℂ) : f z = (z-a) * g z := congrFun eg z
      have hb (z : ℂ) (h : ‖z‖ = 2) : ‖g z‖ ≤ Real.exp B := by
        have hu := hB z h
        rw [hga,norm_mul] at hu
        exact (le_mul_of_one_le_left (norm_nonneg _) (by
          linarith [norm_sub_norm_le z a,(hs a has).1] : 1 ≤ ‖z-a‖)).trans hu
      have hh (z : ℂ) (h : f z ≠ 0) : g z ≠ 0 := by
        rw [hga] at h
        exact right_ne_zero_of_mul h
      have hj (z : ℂ) (hz' : z ∈ ball (0 : ℂ) 1) (h : g z = 0) : z ∈ s :=
        hz z hz' (by rw [hga,h,mul_zero])
      have hv := ih m (Nat.lt_succ_self _) g hg hb (hh _ h0) (hh _ hp) (hh _ hm) hj hng (Nat.le_of_lt_succ hlt')
      have eq (z : ℂ) (h : f z ≠ 0) :
          growth f z = Real.log ‖z-a‖ + growth g z := by
        rw [hga] at h
        unfold growth
        rw [hga,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (left_ne_zero_of_mul h))
          (norm_ne_zero_iff.mpr (right_ne_zero_of_mul h))]
      have hz0 := eq 0 h0
      rw [zero_sub,norm_neg] at hz0
      have hle (z : ℂ) (h : f z ≠ 0) (ht' : ‖z‖ < 1/2) :
          growth f z ≤ 1 + growth g z := by
        rw [eq z h]
        rw [hga] at h
        linarith [Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (left_ne_zero_of_mul h)),
          norm_sub_le z a,(hs a has).1]
      have hl : growth g 0 ≤ growth f 0 + C := by linarith [(hs a has).2]
      have hle0 : growth f 0 ≤ growth g 0 := by
        linarith [Real.log_nonpos (norm_nonneg a) (hs a has).1.le]
      push_cast
      linarith [hle t hp ht,hle (-t) hm (by rwa [norm_neg]),
        mul_le_mul_of_nonneg_right hle0 (sq_nonneg ‖t‖)]
end EAC.ResultI
end
