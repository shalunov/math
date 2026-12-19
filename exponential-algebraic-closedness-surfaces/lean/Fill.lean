module
public import Monodromy
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

namespace Branch
open Polynomial

open Complex
variable {r : ℝ} {P : Eqn} {f : ℂ → ℂ} {e : ℕ} {z : ℂ}

def inside (e : ℕ) (r : ℝ) := (fun z : ℂ => z^e) ⁻¹' ball (0:ℂ) r
theorem open_inside (e : ℕ) (r : ℝ) : IsOpen (inside e r) :=
  isOpen_ball.preimage (continuous_id.pow e)
theorem around (he : 0 < e) (hr : 0 < r) : inside e r ∈ 𝓝 0 :=
  (open_inside _ _).mem_nhds (by simpa [inside,zero_pow he.ne'] using hr)

theorem Sheet.descend_root (s : Sheet P r f) (hz : z ≠ 0) (h : z ∈ inside e r) :
    val P (z^e) (descend f e z) = 0 := by
  have he : exp (e * log z) = z^e := by rw [exp_nat_mul, exp_log hz]
  have hv : (e:ℂ) * log z ∈ H r := by rw [H,mem_preimage,he]; exact h
  exact he ▸ s.root _ hv

/-- Even on the logarithm's cut the descended function is holomorphic.
A displaced logarithm supplies a local expression there. -/
theorem Sheet.descend_diff (s : Sheet P r f) (per : Primitive f e)
    (hz : z ≠ 0) (h : z ∈ inside e r) : DifferentiableAt ℂ (descend f e) z := by
  let L := fun x => log (x/z) + log z
  have hL : DifferentiableAt ℂ L z :=
    ((differentiableAt_log (show z / z ∈ slitPlane by rw [div_self hz]; exact one_mem_slitPlane)).comp (f := fun w : ℂ => w/z) z
      (differentiableAt_id.div_const z)).add_const (log z)
  have eq : ∀ x : ℂ, x ≠ 0 → exp (L x) = x := by
    intro x hx
    rw [show L x = log (x/z) + log z from rfl,exp_add,exp_log (div_ne_zero hx hz),exp_log hz,
      div_mul_cancel₀ _ hz]
  have hv : (e:ℂ) * L z ∈ H r := by rw [H,mem_preimage,exp_nat_mul,eq z hz]; exact h
  have hd := (s.diff.differentiableAt ((open_H _).mem_nhds hv)).comp z (hL.const_mul (e:ℂ))
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hz] with x hx
  exact (congrArg (descend f e) (eq x hx)).symm.trans (per.descend_exp (L x))

open Classical in
def fill (f : ℂ → ℂ) (e : ℕ) := Function.update (descend f e) 0 ((𝓝[≠] 0).limUnder (descend f e))

theorem fill_off (f : ℂ → ℂ) (e : ℕ) (hz : z ≠ 0) : fill f e z = descend f e z := by
  simp [fill,hz]

theorem Sheet.fill_diff (s : Sheet P r f) (per : Primitive f e)
    (hz : z ≠ 0) (h : z ∈ inside e r) : DifferentiableAt ℂ (fill f e) z := by
  apply (s.descend_diff per hz h).congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hz] with x hx
  exact fill_off f e hx

theorem Sheet.fill_cont (s : Sheet P r f) (hm : P.Monic) (hr : 0 < r)
    (per : Primitive f e) : ContinuousAt (fill f e) 0 := by
  obtain ⟨B,hB⟩ := bounded hm r
  rw [fill,continuousAt_update_same]
  apply tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (around per.1 hr)] with z hz h
    exact s.descend_diff per hz h
  · refine ⟨B + ‖descend f e 0‖,eventually_map.mpr ?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (around per.1 hr)] with z hz h
    exact (norm_sub_le _ _).trans (add_le_add_left
      (hB _ (ball_subset_closedBall h) _ (s.descend_root hz h)) _)

structure Chart (P : Eqn) (r : ℝ) (e : ℕ) (g : ℂ → ℂ) : Prop where
  pos : 0 < e
  analytic : AnalyticOnNhd ℂ g (inside e r)
  root : ∀ z ∈ inside e r, val P (z ^ e) (g z) = 0
  simple : InjOn (fun z : ℂ => (z ^ e,g z)) (inside e r)

theorem Sheet.chart (s : Sheet P r f) (hm : P.Monic) (hr : 0 < r)
    (reg : ∀ z ∈ disk r, Regular P z) (per : Primitive f e) : Chart P r e (fill f e) := by
  have hc := s.fill_cont hm hr per
  have h0 : ∀ᶠ z in 𝓝[≠] (0:ℂ), val P (z ^ e) (fill f e z) = 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (around per.1 hr)] with z hz h
    rw [fill_off f e hz]
    exact s.descend_root hz h
  refine ⟨per.1,DifferentiableOn.analyticOnNhd ?_ (open_inside _ _),?_,?_⟩
  · intro z h
    by_cases hz : z = 0
    · subst z
      refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hc).differentiableAt.differentiableWithinAt
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (around per.1 hr)] with x hx ht
      exact s.fill_diff per hx ht
    · exact (s.fill_diff per hz h).differentiableWithinAt
  · intro z h
    by_cases hz : z = 0
    · subst z
      have ht := ((eval_cont P).continuousAt.comp ((continuousAt_id.pow e).prodMk_nhds hc)).tendsto
      exact tendsto_nhds_unique (ht.mono_left nhdsWithin_le_nhds) ((tendsto_const_nhds (x := (0:ℂ))).congr' (h0.mono fun _ h => h.symm))
    · rw [fill_off f e hz]
      exact s.descend_root hz h
  · intro z hz y hy he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    by_cases h : z = 0
    · subst z
      rw [zero_pow per.1.ne'] at h₁
      exact (eq_zero_of_pow_eq_zero h₁.symm).symm
    have h' : y ≠ 0 := fun he => (pow_ne_zero e h) (h₁.trans (by rw [he,zero_pow per.1.ne']))
    rw [fill_off f e h,fill_off f e h'] at h₂
    exact s.inject hr reg per (show z ^ e ∈ disk r from ⟨hz,pow_ne_zero _ h⟩)
      (show y ^ e ∈ disk r from ⟨hy,pow_ne_zero _ h'⟩) (Prod.ext h₁ h₂)

end Branch
end EAC.ResultI
end
