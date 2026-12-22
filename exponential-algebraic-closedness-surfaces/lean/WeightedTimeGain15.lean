module
public import WeightedEdgeStrip15
public import WeightedStripBox15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
def timeBox (s h:ℝ):Set ℂ:=Complex.measurableEquivRealProd ⁻¹' (Icc 0 1 ×ˢ Icc (s-h) (s+h))
theorem timeBox_meas (s h:ℝ):MeasurableSet (timeBox s h):=Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Icc)
theorem timeBox_mass (s:ℝ) {h:ℝ} (hp:0≤h):volume.real (timeBox s h)=2*h:=by
  rw [measureReal_def,timeBox,Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  change (((volume:Measure ℝ).prod volume) (_ ×ˢ _)).toReal=_
  rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc];rw [show s+h-(s-h)=2*h by ring];simp [hp]
theorem timeBox_abs {s h:ℝ} {t:ℂ} (ht:t∈timeBox s h):|t.im-s|≤h:=by
  have h1:s-h≤t.im:=ht.2.1;have h2:t.im≤s+h:=ht.2.2;exact abs_le.mpr ⟨by linarith,by linarith⟩

def mixedVal (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (q δ:ℝ) (x u v:Vec n):ℝ:=
  (mixedLevi (potential (imaginary A) q) (potential (imaginary B) δ) x u v).re

/-- Gain c/ε on a strip of area 2ε gives strictly positive integrated
mass, uniformly in BOTH the moving and fixed fan widths. -/
theorem time_gain (A:I→Vec n→L[ℂ]ℂ) (a:I→ℝ) (B:J→Vec n→L[ℂ]ℂ)
    {q ε δ:ℝ} (qp:0<q) (ep:0<ε) (dp:0<δ) (x u v:Vec n) (i j:I) (c s:ℝ)
    (g:ℂ→ℝ) (gn:∀t,0≤g t) (f₀:ℝ) (fp:0≤f₀) (plateau:∀t∈timeBox s ε,f₀≤g t)
    (near:∀t∈timeBox s ε,(∀k,imaginary (displace A a) k (timePair t x)≤ imaginary (displace A a) i (timePair t x)+c*ε) ∧
      (∀k,imaginary (displace A a) k (timePair t x)≤ imaginary (displace A a) j (timePair t x)+c*ε))
    (ig:Integrable (fun t=>g t*mixedVal (displace A a) (displace B 0) ε δ (timePair t x) (timePair 0 u) (timePair 0 v)) volume):
    q*(Real.exp (-c)/(Fintype.card I:ℝ))^2*f₀*mixedVal (binary (A i-A j)) B q δ x u v≤
      ∫t:ℂ,g t*mixedVal (displace A a) (displace B 0) ε δ (timePair t x) (timePair 0 u) (timePair 0 v):=by
  let L:=A i-A j
  let f:=fun t=>g t*mixedVal (displace A a) (displace B 0) ε δ (timePair t x) (timePair 0 u) (timePair 0 v)
  let T:=timeBox s ε
  let d:=(Real.exp (-c)/(Fintype.card I:ℝ))^2
  let E:=normalEnergy B δ L x u v
  have en:0≤E:=normalEnergy_nonneg B dp L x u v
  have dn:0≤d:=sq_nonneg _
  have hb:pairWeight (imaginary (binary L)) q x 0 1≤1/(2*q):=by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (mul_le_of_le_one_right (weights_pos ..).le (weights_le_one _ _ _ _)).trans (weights_le_one _ _ _ _)
  have old:q*mixedVal (binary L) B q δ x u v≤E:=by
    rw [mixedVal,binary_energy B qp dp L x u v,←mul_assoc]
    apply mul_le_of_le_one_left en
    have t:=(le_div_iff₀ (by positivity:0<2*q)).mp hb;linarith
  have low (t:ℂ) (ht:t∈T):f₀*(d/(2*ε)*E)≤f t:=
    mul_le_mul (plateau t ht) (new_energy A a B ep dp t x u v i j c (near t ht).1 (near t ht).2) (mul_nonneg (div_nonneg dn (by positivity)) en) (gn t)
  have fin:volume T≠⊤:=by
    change volume (timeBox s ε)≠⊤
    rw [timeBox,Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
    change ((volume:Measure ℝ).prod volume) (_ ×ˢ _)≠⊤
    rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc];finiteness
  have mono:(∫t in T,f₀*(d/(2*ε)*E))≤∫t in T,f t:=
    setIntegral_mono_on (integrableOn_const fin) ig.integrableOn (timeBox_meas ..) low
  rw [setIntegral_const,smul_eq_mul,show volume.real T=2*ε from timeBox_mass s ep.le] at mono
  change q*d*f₀*mixedVal (binary L) B q δ x u v≤∫t,f t
  calc _=(d*f₀)*(q*mixedVal (binary L) B q δ x u v):=by ring
       _≤(d*f₀)*E:=mul_le_mul_of_nonneg_left old (mul_nonneg dn fp)
       _=2*ε*(f₀*(d/(2*ε)*E)):=by field_simp
       _≤_:=mono.trans (setIntegral_le_integral ig (ae_of_all _ (fun t=>mul_nonneg (gn t) (mixed_nonneg _ _ ep dp ..))))
end EAC.ResultI.Weighted15.Fan
end
