module
public import SKColdPeriodizedTailExact

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
namespace SKCold.Winding

/-- Zero image retained, all other images bounded uniformly across the
centered period. The coefficient is 2; no claim of sharpness. -/
theorem periodizedBath_centered_residual {β t : ℝ} (hβ : 0<β)
    {K : ℝ → ℝ} (hI : Integrable K) (he : Function.Even K)
    (hn : ∀ x,0≤K x) (hm : AntitoneOn K (Ici (0:ℝ)))
    (ht : t∈Icc (-(β/2)) (β/2)) :
    0≤periodizedBath β K t-K t ∧
      periodizedBath β K t-K t≤(∫ x,K x)/(β/2) := by
  let h := β/2
  have hh : 0<h := half_pos hβ
  let f : ℤ→ℝ := fun k => K |h*(k:ℝ)|
  let g : ℤ→ℝ := fun k => K (t+(k:ℝ)*β)
  let d : ℝ → ℤ → ℝ := fun a k => if k=0 then a else 0
  have hd (a : ℝ) : HasSum (d a) a := hasSum_ite_eq 0 a
  have hf : Summable f := sampled_bath_real_summable hh hI he hn hm
  have hg : Summable g := periodizedBath_summable_centered hβ hI he hn hm ht
  have hLo : K t≤∑' k,g k := by
    simpa only [g,Int.cast_zero,zero_mul,add_zero] using hg.le_tsum (0:ℤ) (fun k _ => hn _)
  have hT : (∑' k,g k)+K 0≤(∑' k,f k)+K t := by
    rw [←(hd (K 0)).tsum_eq,←(hd (K t)).tsum_eq,←hg.tsum_add (hd (K 0)).summable,
      ←hf.tsum_add (hd (K t)).summable]
    refine (hg.add (hd (K 0)).summable).tsum_le_tsum (fun k => ?_) (hf.add (hd (K t)).summable)
    by_cases hk : k=0
    · subst k
      simp only [f,g,d,if_pos rfl,Int.cast_zero,mul_zero,zero_mul,add_zero,abs_zero,add_comm (K t) (K 0),le_refl]
    · simp only [d,if_neg hk,add_zero,f,g]
      have hc : t∈Icc (-β/2) (β/2) := by simpa only [neg_div] using ht
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hn _),h] using periodized_image_bound hβ he hn hm k hc
  have hMass : h*(∑' k,f k)≤(∫ x,K x)+h*K 0 := by
    have hR : 0≤(∫ x,K x)+h*K 0 := add_nonneg (integral_nonneg hn) (mul_nonneg hh.le (hn 0))
    apply (ENNReal.ofReal_le_ofReal_iff hR).mp
    calc
      ENNReal.ofReal (h*(∑' k,f k)) = ∑' k : ℤ,ENNReal.ofReal (h*f k) := by
        rw [←hf.tsum_mul_left]
        exact ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hh.le (hn _)) (hf.mul_left h)
      _ = mass (physicalBath K h) := by
        apply tsum_congr
        intro k
        exact ENNReal.ofReal_mul hh.le
      _ ≤ _ := physicalBath_mass hh hI he hn hm
  refine ⟨sub_nonneg.mpr hLo, (le_div_iff₀ hh).mpr ?_⟩
  change ((∑' k,g k)-K t)*h≤∫ x,K x
  nlinarith only [hMass,mul_le_mul_of_nonneg_right hT hh.le]

end SKCold.Winding
end
#print axioms SKCold.Winding.periodizedBath_centered_residual
