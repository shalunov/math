module
public import WeightedTrueHeightMinor16
public import WeightedStripBox15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Fan
open StrictCone StrictCone.Freeze15
def contactRect (v:Fin 2→ℝ)(r ε:ℝ):Set (Vec 2):=univ.pi fun j=>
  Complex.measurableEquivRealProd ⁻¹' (Icc (-ε) ε ×ˢ Icc (v j-r) (v j+r))
theorem rect_measure (v:Fin 2→ℝ)(r ε:ℝ):volume (contactRect v r ε)=(ENNReal.ofReal (2*ε)*ENNReal.ofReal (2*r))^2:=by
  rw [contactRect,volume_pi_pi]
  have c(j:Fin 2):volume (Complex.measurableEquivRealProd ⁻¹' (Icc (-ε) ε ×ˢ Icc (v j-r) (v j+r)))=ENNReal.ofReal (2*ε)*ENNReal.ofReal (2*r):=by
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
    change ((volume:Measure ℝ).prod volume) (_ ×ˢ _)=_
    rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc];congr 2 <;>ring
  simp only [Fin.prod_univ_two,c,pow_two]
theorem rect_sides {v:Fin 2→ℝ}{r ε:ℝ}(rp:0≤r)(ep:0≤ε){x:Vec 2}(hx:x∈contactRect v r ε):
    let y:=fun j=>(x j).im
    dist y v≤r ∧dist x (imagCenter y)≤ε ∧dist (imagCenter y) (imagCenter v)≤r:=by
  intro y
  have h(j:Fin 2):(-ε≤(x j).re ∧(x j).re≤ε)∧(v j-r≤(x j).im ∧(x j).im≤v j+r):=hx j (mem_univ _)
  have a(j):|(x j).im-v j|≤r:=abs_le.mpr ⟨by linarith [(h j).2.1],by linarith [(h j).2.2]⟩
  refine ⟨(dist_pi_le_iff rp).mpr (fun j=>a j),(dist_pi_le_iff ep).mpr ?_,(dist_pi_le_iff rp).mpr ?_⟩
  · intro j;rw [dist_eq_norm]
    have eq:x j-imagCenter y j=((x j).re:ℂ):=by apply Complex.ext <;>simp [imagCenter,imagScalar,y]
    rw [eq,Complex.norm_real];exact abs_le.mpr (h j).1
  · intro j;simp only [dist_eq_norm,imagCenter,imagScalar,←mul_sub,norm_mul,norm_I,one_mul,←ofReal_sub,Complex.norm_real];exact a j
end EAC.ResultI.Weighted15.Fan
end
