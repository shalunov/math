module

public import SKFockFoldedCutoffLimit
public import SKColdCyclicContinuousBath

@[expose] public section

namespace SKFock

open MeasureTheory Set Filter SKCold.Winding
open scoped Topology BigOperators

theorem exponential_winding_hasSum_on_period {Ω β t : ℝ} (hΩ : 0<Ω) (hb : 0<β)
    (ht : 0≤t) (htb : t≤β) :
    HasSum (fun k : ℤ => Transfer.free Ω (t+(k:ℝ)*β)) (foldedOsc Ω β t) := by
  let r := Real.exp (-Ω*β)
  have hr : 0≤r := Real.exp_nonneg _
  have hlt : r<1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hΩ hb])
  have h₁ (k : ℕ) : Transfer.free Ω (t+(((k:ℤ):ℝ))*β) = Real.exp (-Ω*t)*r^k := by
    simp only [Int.cast_natCast]
    have hk : 0≤(k:ℝ) := by positivity
    rw [Transfer.free,abs_of_nonneg (add_nonneg ht (mul_nonneg hk hb.le))]
    unfold r
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    ring
  have h₂ (k : ℕ) : Transfer.free Ω (t+((-(k+1:ℤ)):ℝ)*β) =
      Real.exp (-Ω*(β-t))*r^k := by
    simp only [Int.cast_add,Int.cast_natCast,Int.cast_one]
    have hk : 0≤(k:ℝ) := by positivity
    have harg : t+-((k:ℝ)+1)*β≤0 := by nlinarith [mul_nonneg hk hb.le]
    rw [Transfer.free,abs_of_nonpos harg]
    unfold r
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    ring
  let f (k : ℤ) := Transfer.free Ω (t+(k:ℝ)*β)
  have hp : HasSum (fun k : ℕ => f k) (Real.exp (-Ω*t)*(1-r)⁻¹) := by
    rw [show (fun k : ℕ => f k) = (fun k => Real.exp (-Ω*t)*r^k) from funext h₁]
    exact (hasSum_geometric_of_lt_one hr hlt).mul_left _
  have hn : HasSum (fun k : ℕ => f (-(k+1))) (Real.exp (-Ω*(β-t))*(1-r)⁻¹) := by
    have he : (fun k : ℕ => f (-(k+1))) = (fun k => Real.exp (-Ω*(β-t))*r^k) := by
      funext k
      unfold f
      simpa only [Int.cast_neg] using h₂ k
    rw [he]
    exact (hasSum_geometric_of_lt_one hr hlt).mul_left _
  have h := HasSum.of_nat_of_neg_add_one (f := f) hp hn
  convert h using 1
  unfold foldedOsc r
  ring

theorem phase_plus_integer (β t : ℝ) (hb : 0<β) :
    physicalCutoffPhase β t + (⌊t/β⌋ : ℝ)*β = t := by
  unfold physicalCutoffPhase Int.fract
  field_simp [hb.ne']
  ring

theorem exponential_winding_summable {Ω β : ℝ} (hΩ : 0<Ω) (hb : 0<β) (t : ℝ) :
    Summable (fun k : ℤ => Transfer.free Ω (t+(k:ℝ)*β)) := by
  let p := physicalCutoffPhase β t
  let j : ℤ := ⌊t/β⌋
  have hp := physicalCutoffPhase_range hb t
  have hs := (exponential_winding_hasSum_on_period hΩ hb hp.1 hp.2.le).summable
  refine (hs.comp_injective (fun {a b} h => add_left_cancel h : Function.Injective (fun k : ℤ => j+k))).congr fun k => ?_
  change Transfer.free Ω (p+((j+k : ℤ):ℝ)*β) = _
  have he : p+((j+k : ℤ):ℝ)*β=t+(k:ℝ)*β := by
    push_cast
    linarith [phase_plus_integer β t hb]
  rw [he]

theorem periodized_exponential_exact {Ω β : ℝ} (hΩ : 0<Ω) (hb : 0<β) (t : ℝ) :
    periodizedBath β (Transfer.free Ω) t = periodicOsc Ω β t := by
  let p := physicalCutoffPhase β t
  let j : ℤ := ⌊t/β⌋
  have hp := physicalCutoffPhase_range hb t
  have hroll := periodizedBath_add_integer β (Transfer.free Ω) p j
  change periodizedBath β (Transfer.free Ω) (p+(j:ℝ)*β) = _ at hroll
  change periodizedBath β (Transfer.free Ω)
    (physicalCutoffPhase β t + (⌊t/β⌋:ℝ)*β) = _ at hroll
  rw [phase_plus_integer β t hb] at hroll
  exact hroll.trans (exponential_winding_hasSum_on_period hΩ hb hp.1 hp.2.le).tsum_eq

/-- Exact match between the tagged-line winding bath and constructive
Mehler folded finite modes, for every real lag and physical β>0. -/
theorem actual_cutoff_periodization_eq_fold (μ : Measure ℝ) {β : ℝ} (hb : 0<β) (n : ℕ) :
    periodizedBath β (bareTime μ n) = thermalCutoffBare μ β n := by
  funext t
  unfold periodizedBath bareTime thermalCutoffBare
  rw [Summable.tsum_finsetSum (fun j _ =>
    (exponential_winding_summable (cutoffGrid_pos n j) hb t).mul_left (cutoffWeight μ n j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [tsum_mul_left]
  exact congrArg (fun x => cutoffWeight μ n j*x)
    (periodized_exponential_exact (cutoffGrid_pos n j) hb t)

end SKFock

#print axioms SKFock.actual_cutoff_periodization_eq_fold
