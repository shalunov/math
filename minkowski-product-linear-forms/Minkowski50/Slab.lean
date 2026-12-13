module

public import Minkowski50.SlabConcave
public import Minkowski50.SPack
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Inhomogeneous
variable {n : ℕ}
open Cert

def fixedCost (d : ℕ) (t w : ℝ) :=
  log (((d:ℝ)+1)^2*2*π*d) - log (w^2*16*t^2)

lemma log_edge {d s : ℕ} {r t w : ℝ} (hd : 0 < d) (hr : 1 ≤ r) (ht : 0 < t)
    (hw : 0 < w) (h : 0 < coast r t) :
    Edge d s r t w ↔ fixedCost d t w ≤ ((2*s+2:ℕ):ℝ)*log r + tariffLog d (coast r t) := by
  have hp := frac_good d (coast_le hr ht)
  have hr' : 0 < r := by linarith
  have hc : 0 < ((d:ℝ)+1)^2*2*π*d := by positivity
  have hc' : 0 < w^2*16*t^2 := by positivity
  rw [Edge,and_iff_right h]
  unfold price value fixedCost tariffLog
  rw [show w^2*16*r^(2*s+2)*t^2*(coast r t)^(d+1) =
    w^2*16*t^2*(r^(2*s+2)*(coast r t)^(d+1)) by ring]
  change _*(1-frac d*coast r t)^2 ≤ _ ↔ _
  rw [← log_le_log_iff (mul_pos hc (pow_pos hp _)) (mul_pos hc' (by positivity)),
    log_mul hc.ne' (by positivity), log_mul hc'.ne' (by positivity),
    log_mul (pow_ne_zero _ hr'.ne') (pow_ne_zero _ h.ne'),
    log_pow, log_pow, log_pow, Nat.cast_ofNat, Nat.cast_add d 1,Nat.cast_one]
  constructor <;> intro hx <;> linarith

lemma interpolate_edge {d s : ℕ} {l r h t w : ℝ} (hd : 1 ≤ d) (hl : 1 ≤ l) (ht : 0 < t)
    (hw : 0 < w) (he : Edge d s l t w) (he' : Edge d s h t w)
    (hlr : l ≤ r) (hrh : r ≤ h) :
    Edge d s r t w := by
  have hr := hl.trans hlr
  have hh := hr.trans hrh
  have hl' : 0 < l := by linarith
  have hr' : 0 < r := by linarith
  have hh' : 0 < h := by linarith
  have hseg : log r ∈ segment ℝ (log l) (log h) := by
    rw [segment_eq_Icc (log_le_log hl' (hlr.trans hrh))]
    exact ⟨log_le_log hl' hlr,log_le_log hr' hrh⟩
  obtain ⟨a,b,ha,hb,hab,hlog⟩ := hseg
  simp only [smul_eq_mul] at hlog
  have hconc := coast_log_concave hr' hl' hh' ht ha hb hab hlog
  have hpos : 0 < a*coast l t+b*coast h t := by
    rcases ha.eq_or_lt with ha|ha
    · rw [← ha,zero_mul,zero_add]
      have hb' : b=1 := by linarith
      simpa [hb'] using he'.1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha he.1) (mul_nonneg hb he'.1.le)
  have hc := (tariffLog_concave hd).2
    (show coast l t ∈ Ioc (0:ℝ) (1/2) from ⟨he.1,coast_le hl ht⟩)
    (show coast h t ∈ Ioc (0:ℝ) (1/2) from ⟨he'.1,coast_le hh ht⟩)
    ha hb hab
  simp only [smul_eq_mul] at hc
  have htlog := hc.trans (tariffLog_mon d hpos (coast_le hr ht) hconc)
  apply (log_edge hd hr ht hw (hpos.trans_le hconc)).mpr
  have hlb := (log_edge hd hl ht hw he.1).mp he
  have hhb := (log_edge hd hh ht hw he'.1).mp he'
  rw [← hlog]
  nlinarith only [mul_le_mul_of_nonneg_left hlb ha,mul_le_mul_of_nonneg_left hhb hb,
    congrArg (fun z => z*fixedCost d t w) hab, htlog]

theorem slab_all : SlabBound := by
  intro d s hd _ l h t w hl _ ht ht2 hw he he' V hV hslab
  have ht' : 0 < t := by nlinarith
  have hd' : 0 < d := by omega
  have hw' : 0 < w := by
    have h := (edge_iff hd' hl ht' hw he.1).mp he
    have hpos := tariff_pos hd' ((coast_le hl ht').trans (by norm_num : (1:ℝ)/2 ≤ 1))
    rcases hw.eq_or_lt with hw | hw
    · rw [← hw,zero_mul,zero_mul,zero_mul] at h
      exact (not_le.mpr hpos h).elim
    · exact hw
  exact slab_uniform (by omega) ht' hw V id hV.2 hV.1 (fun x hx =>
    interpolate_edge hd' hl ht' hw' he he' (hslab x hx).1 (hslab x hx).2)

end Inhomogeneous
end
