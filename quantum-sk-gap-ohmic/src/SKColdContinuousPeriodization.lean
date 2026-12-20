module
public import SKColdPhysicalMeshMajorant
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set Finset
open scoped ENNReal Classical
namespace SKCold.Winding

def periodizedBath (β : ℝ) (K : ℝ → ℝ) (t : ℝ) : ℝ := ∑' k : ℤ,K (t+(k:ℝ)*β)

theorem sampled_bath_real_summable {h : ℝ} (hh : 0<h) {K : ℝ → ℝ}
    (hI : Integrable K) (he : Function.Even K) (hn : ∀ t,0≤K t)
    (hm : AntitoneOn K (Ici (0:ℝ))) :
    Summable fun z : ℤ => K |h*(z:ℝ)| := by
  have hmB : mass (physicalBath K h)≠∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (physicalBath_mass hh hI he hn hm)
  have hs := ENNReal.summable_toReal hmB
  have heq (z : ℤ) : (physicalBath K h z).toReal=h*K |h*(z:ℝ)| := by
    change (ENNReal.ofReal h*ENNReal.ofReal (K |h*(z:ℝ)|)).toReal=_
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hh.le,ENNReal.toReal_ofReal (hn _)]
  simp_rw [heq] at hs
  have ha := hs.mul_left h⁻¹
  have hw : (fun z : ℤ => h⁻¹*(h*K |h*(z:ℝ)|))=fun z : ℤ => K |h*(z:ℝ)| := by
    funext z
    rw [←mul_assoc,inv_mul_cancel₀ hh.ne',one_mul]
  rwa [hw] at ha

theorem periodized_image_bound {β : ℝ} (hβ : 0<β) {K : ℝ → ℝ}
    (he : Function.Even K) (hn : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ)))
    (k : ℤ) {t : ℝ} (ht : t∈Icc (-β/2) (β/2)) :
    ‖K (t+(k:ℝ)*β)‖≤K |(β/2)*(k:ℝ)| := by
  rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]
  have hEven (x : ℝ) : K |x|=K x := by
    by_cases hx : 0≤x
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg (lt_of_not_ge hx),he x]
  rw [←hEven (t+(k:ℝ)*β)]
  have h0 : |(β/2)*(k:ℝ)| ∈ Ici (0:ℝ) := by
    change 0≤ |(β/2)*(k:ℝ)|
    exact abs_nonneg _
  have h1 : |t+(k:ℝ)*β| ∈ Ici (0:ℝ) := by
    change 0≤ |t+(k:ℝ)*β|
    exact abs_nonneg _
  apply hm h0 h1
  by_cases hk : k=0
  · simp [hk]
  · have hi : (1:ℝ)≤ |(k:ℝ)| := by
      have hz : (1:ℤ)≤|k| := by
        rcases lt_or_gt_of_ne hk with h|h
        · rw [abs_of_neg h]; omega
        · rw [abs_of_pos h]; omega
      exact_mod_cast hz
    have ha : |t|≤β/2 := abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
    have htri : |(k:ℝ)*β|≤|t+(k:ℝ)*β|+|t| := by
      calc
        _ = |(t+(k:ℝ)*β)-t| := by congr 1; ring
        _ ≤ |(t+(k:ℝ)*β)-0|+|0-t| := abs_sub_le _ _ _
        _ = _ := by simp
    rw [abs_mul,abs_of_pos (half_pos hβ)]
    rw [abs_mul,abs_of_pos hβ] at htri
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) hβ.le]

/-- The actual continuous periodization converges uniformly on centered
representatives, so fixed-circle physical Riemann quadrature sees a genuine
bounded continuous kernel, not just pointwise series evaluations. -/
theorem periodizedBath_continuousOn {β : ℝ} (hβ : 0<β) {K : ℝ → ℝ}
    (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hn : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) :
    ContinuousOn (periodizedBath β K) (Icc (-β/2) (β/2)) := by
  unfold periodizedBath
  exact continuousOn_tsum (fun k =>
    (hC.comp (continuous_id.add (continuous_const (y := (k:ℝ)*β)))).continuousOn)
    (sampled_bath_real_summable (half_pos hβ) hI he hn hm)
    (fun k _ ht => periodized_image_bound hβ he hn hm k ht)

end SKCold.Winding
end
#print axioms SKCold.Winding.periodizedBath_continuousOn
