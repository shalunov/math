module
public import Directions
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

abbrev Scale := ℝ × ℂ
def toward (w : ℂ) := (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w
def atEnd (x : Scale) : ℂ := x.1 / x.2
def rate (d : ℕ) (f : ℂ → ℂ) (x : Scale) := x.1 ^ d * growth f (atEnd x)

variable {w : ℂ} {d : ℕ} {p b : ℂ → ℂ}

theorem scale_pos (w : ℂ) : ∀ᶠ x in toward w, 0 < x.1 :=
  tendsto_fst.eventually self_mem_nhdsWithin

theorem scale_zero (w : ℂ) : Tendsto (fun x => x.1) (toward w) (𝓝 (0 : ℝ)) :=
  tendsto_nhds_of_tendsto_nhdsWithin (s := Ioi 0) tendsto_fst

theorem scale_pow (w : ℂ) (hd : 0 < d) : Tendsto (fun x => x.1 ^ d) (toward w) (𝓝 (0 : ℝ)) := by
  simpa only [zero_pow hd.ne'] using (scale_zero w).pow d

theorem approach (hw : w ≠ 0) : Tendsto atEnd (toward w) (𝓝[≠] (0 : ℂ)) := by
  have h : Tendsto Prod.snd (toward w) (𝓝 w) := tendsto_snd
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa [atEnd] using! (scale_zero w).ofReal.div h hw
  · filter_upwards [scale_pos w,h.eventually_ne hw] with x hx hx'
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') hx'

theorem coeff_rate (hw : w ≠ 0) (hd : 0 < d) (hb : UnitGerm b) :
    Tendsto (rate d b) (toward w) (𝓝 0) := by
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp
    ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero hb.1).mpr hb.2)
  obtain ⟨g,hg,hg0,he⟩ := (meromorphicOrderAt_eq_int_iff hb.1).mp hn.symm
  have hl : Tendsto (fun x => x.1 ^ d * Real.log x.1) (toward w) (𝓝 0) := by
    have h := (tendsto_log_mul_rpow_nhdsGT_zero (by exact_mod_cast hd : 0 < (d:ℝ))).comp
      (tendsto_fst : Tendsto Prod.fst (toward w) (𝓝[>] (0 : ℝ)))
    simpa only [toward,Function.comp_def,Real.rpow_natCast,mul_comm] using h
  have hu : Tendsto Prod.snd (toward w) (𝓝 w) := tendsto_snd
  have ht := (scale_pow w hd).mul (hu.norm.log (norm_ne_zero_iff.mpr hw))
  have hq := hg.continuousAt.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin (approach hw))
  have hv := (scale_pow w hd).mul (hq.norm.log (norm_ne_zero_iff.mpr hg0))
  have hk := ((hl.sub ht).const_mul (n:ℝ)).add hv
  simp only [zero_mul,sub_zero,mul_zero,add_zero] at hk
  apply hk.congr'
  filter_upwards [(approach hw).eventually he,scale_pos w,hu.eventually_ne hw,
    hq.eventually_ne hg0,(approach hw).eventually self_mem_nhdsWithin] with x hx hx' hy hz hu'
  change atEnd x ≠ 0 at hu'
  change g (atEnd x) ≠ 0 at hz
  change x.2 ≠ 0 at hy
  simp only [rate,growth,hx,sub_zero,smul_eq_mul,norm_mul,
    Real.log_mul (zpow_ne_zero _ (norm_ne_zero_iff.mpr hu')) (norm_ne_zero_iff.mpr hz),
    norm_zpow,Real.log_zpow,Function.comp_apply]
  rw [show ‖atEnd x‖ = x.1 / ‖x.2‖ by simp [atEnd,abs_of_pos hx'],
    Real.log_div hx'.ne' (norm_ne_zero_iff.mpr hy)]
  ring

theorem phase_rate (hw : w ≠ 0) {a : ℂ} (hp : Leading p d a) :
    Tendsto (fun x => x.1^d * (p (atEnd x)).re) (toward w) (𝓝 (lead d a w)) := by
  have hu : Tendsto Prod.snd (toward w) (𝓝 w) := tendsto_snd
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    ((Tendsto.comp hp (approach hw)).mul (hu.pow d))
  apply ht.congr'
  filter_upwards [hu.eventually_ne hw] with x hx
  change x.2 ≠ 0 at hx
  change ((atEnd x ^ d * p (atEnd x)) * x.2^d).re = _
  rw [mul_right_comm,← mul_pow,show atEnd x * x.2 = x.1 from div_mul_cancel₀ _ hx,
    ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem term_rate (hw : w ≠ 0) (hd : 0 < d) {a : ℂ} (hb : UnitGerm b)
    (hp : Leading p d a) : Tendsto (rate d (term b p)) (toward w) (𝓝 (lead d a w)) := by
  have hh := (coeff_rate hw hd hb).add (phase_rate hw hp)
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [(approach hw).eventually hb.2] with x hx
  simp only [rate,growth,term,norm_mul,Complex.norm_exp,
    Real.log_mul (norm_ne_zero_iff.mpr hx) (Real.exp_pos _).ne',Real.log_exp,mul_add]
end EAC.ResultI
end
