module
public import SKNativeDeficitVariationalCore
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
namespace SKCold.Deficit

def stieltjes (ν : Measure ℝ) (t : ℝ→ℝ) (z : ℝ) : ℝ := ∫ w,1/(z+t w) ∂ν

private theorem bounded_mul {ν : Measure ℝ} {f g : ℝ→ℝ} (hf : Integrable f ν)
    (hg : Measurable g) {B : ℝ} (hB : ∀ᵐ w ∂ν, ‖g w‖≤B) :
    Integrable (fun w=>f w*g w) ν := by
  refine (hf.mul_const B).mono (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [hB] with w hw
  change ‖f w*g w‖≤‖f w*B‖
  rw [norm_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hw.trans (le_abs_self _)) (abs_nonneg _)

/-- A direct measure-theoretic proof of the exact R102 Schur-reciprocal
Jensen bounds (both sides), bypassing general Bernstein reciprocity.
Only the positive Stieltjes measure and its actual moments enter. -/
theorem stieltjes_reciprocal_jensen (ν : Measure ℝ) [IsFiniteMeasure ν]
    (t : ℝ→ℝ) (htm : Measurable t) (ht : ∀ᵐ w ∂ν,0<t w)
    (htI : Integrable t ν) (ht₂ : Integrable (fun w=>t w^2) ν)
    (hi₀ : Integrable (fun w=>1/t w) ν)
    (hStatic : stieltjes ν t 0≤1/2) {M N R : ℝ}
    (hM : ν.real univ=M) (hMp : 0<M)
    (hN : (∫ w,t w ∂ν)=N) (hR : (∫ w,t w^2 ∂ν)=R)
    (hk : 0<N-2*M^2) {z : ℝ} (hz : 0<z) :
    let k := N-2*M^2
    let L := R-N^2/M
    let h := (stieltjes ν t z)⁻¹-2-z/M
    0≤L ∧ k*z/(z+L/k)≤M^2*h ∧ M^2*h≤k := by
  dsimp only
  let piR := stieltjes ν t z
  let k := N-2*M^2
  let L := R-N^2/M
  have hOne : (∫ _ : ℝ,(1:ℝ) ∂ν)=M := by rw [integral_const,smul_eq_mul,mul_one,hM]
  have hν : 0<ν univ := by
    refine (ENNReal.toReal_pos_iff.mp ?_).1
    change 0<ν.real univ
    rwa [hM]
  have him (q : ℝ) : Measurable (fun w=>1/(q+t w)) :=
    measurable_const.div (measurable_const.add htm)
  have hiv : Integrable (fun w=>1/(z+t w)) ν := by
    refine (integrable_const (1/z)).mono' (him z).aestronglyMeasurable ?_
    filter_upwards [ht] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (one_div_nonneg.mpr (by positivity))]
    exact one_div_le_one_div_of_le hz (by linarith)
  have hpiR : 0<piR := by
    apply (integral_pos_iff_support_of_nonneg_ae _ hiv).mpr
    · exact hν.trans_le (measure_mono_ae (ht.mono fun w hw _=>
        (div_pos (by norm_num) (by positivity : 0<z+t w)).ne'))
    · exact ht.mono fun w hw=>one_div_nonneg.mpr (by positivity)
  let g (w : ℝ) := (M/piR)*(1/(z+t w))
  let u (w : ℝ) := g w-1
  let B := (M/piR)*(1/z)+1
  have hgM : Measurable g := measurable_const.mul (him z)
  have huM : Measurable u := hgM.sub measurable_const
  have huB : ∀ᵐ w ∂ν,‖u w‖≤B := by
    filter_upwards [ht] with w hw
    have h := one_div_le_one_div_of_le hz (show z≤z+t w by linarith)
    change |g w-1|≤_
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (by unfold g; positivity),abs_one]
    exact add_le_add (mul_le_mul_of_nonneg_left h (by positivity : 0≤M/piR)) le_rfl
  have hu₂B : ∀ᵐ w ∂ν,‖u w^2‖≤B^2 := huB.mono fun w hw=>by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hw _
  have hgu : (∫ w,g w ∂ν)=M := by
    unfold g
    rw [integral_const_mul]
    change M/piR*piR=M
    field_simp [hpiR.ne']
  have hui : Integrable u ν := (hiv.const_mul (M/piR)).sub (integrable_const 1)
  have hu : (∫ w,u w ∂ν)=0 := by
    unfold u
    rw [integral_sub (hiv.const_mul _) (integrable_const _),hgu,hOne,sub_self]
  have hu₂ : Integrable (fun w=>u w^2) ν := (integrable_const (B^2)).mono'
    (huM.pow_const 2).aestronglyMeasurable hu₂B
  have htu := bounded_mul htI huM huB
  have htu₂ := bounded_mul htI (huM.pow_const 2) hu₂B
  let d := ∫ w,t w*u w ∂ν
  let p := ∫ w,u w^2 ∂ν
  let q := ∫ w,t w*u w^2 ∂ν
  have hp : 0≤p := integral_nonneg (fun _=>sq_nonneg _)
  have hq : 0≤q := integral_nonneg_of_ae (ht.mono fun w hw=>mul_nonneg hw.le (sq_nonneg _))
  let c := N/M
  have hc₂ : Integrable (fun w=>(t w-c)^2) ν := by
    have he : (fun w=>(t w-c)^2)=(fun w=>t w^2-2*c*t w+c^2) := by ext w; ring
    rw [he]
    exact (ht₂.sub (htI.const_mul (2*c))).add (integrable_const (c^2))
  have hcl : (∫ w,(t w-c)^2 ∂ν)=L := by
    have he : (fun w=>(t w-c)^2)=(fun w=>t w^2-2*c*t w+c^2) := by ext w; ring
    have hCt : Integrable (fun w=>t w^2-2*c*t w) ν := ht₂.sub (htI.const_mul (2*c))
    rw [he,integral_add hCt (integrable_const (c^2)),
      integral_sub ht₂ (htI.const_mul (2*c)),integral_const_mul,hR,hN,
      integral_const,smul_eq_mul,hM]
    unfold L c
    field_simp [hMp.ne']
    ring
  have hL : 0≤L := hcl ▸ integral_nonneg (fun w=>sq_nonneg (t w-c))
  have hcu : Integrable (fun w=>(t w-c)*u w) ν :=
    bounded_mul (htI.sub (integrable_const c)) huM huB
  have hcd : (∫ w,(t w-c)*u w ∂ν)=d := by
    simp_rw [sub_mul]
    rw [integral_sub htu (hui.const_mul c),integral_const_mul,hu,mul_zero,sub_zero]
  have hLp : d^2≤L*p := by
    have h := ordinary_covariance_cauchy hc₂ hu₂ hcu
    rwa [hcd,hcl] at h
  have hi0 : (∫ w,1/t w ∂ν)≤1/2 := by simpa only [stieltjes,zero_add] using hStatic
  have hDq : d^2≤k*q := by
    rw [mul_comm k q]
    apply scalar_discriminant_product
    intro y
    let v (w : ℝ) := 1+y*u w
    have hv : Integrable v ν := (integrable_const 1).add (hui.const_mul y)
    have htv : Integrable (fun w=>t w*(v w)^2) ν := by
      have that : (fun w=>t w*(v w)^2)=(fun w=>t w*u w^2*y^2+2*(t w*u w)*y+t w) := by
        ext w
        unfold v
        ring
      rw [that]
      exact ((htu₂.mul_const (y^2)).add ((htu.const_mul 2).mul_const y)).add htI
    have hv1 : (∫ w,v w ∂ν)=M := by
      unfold v
      rw [integral_add (integrable_const 1) (hui.const_mul y),integral_const_mul,hOne,hu,
        mul_zero,add_zero]
    have htV : (∫ w,t w*(v w)^2 ∂ν)=q*y^2+2*d*y+N := by
      have that : (fun w=>t w*(v w)^2)=(fun w=>t w*u w^2*y^2+2*(t w*u w)*y+t w) := by
        ext w
        unfold v
        ring
      rw [that,polynomial_integral htu₂ htu htI,hN]
    have hV0 := integral_nonneg_of_ae (μ:=ν) (ht.mono fun w hw=>
      (mul_nonneg hw.le (sq_nonneg (v w))))
    have hC := weighted_cauchy ht hi₀ hv htv
    rw [hv1] at hC
    have hBound := hC.trans (mul_le_mul_of_nonneg_right hi0 hV0)
    rw [htV] at hBound
    unfold k
    linarith only [hBound]
  have hEnergy : M^2/piR=N+z*M+2*d+q+z*p := by
    have he (w : ℝ) (hw : 0<t w) :
        (z+t w)*g w^2=(M/piR)^2*(1/(z+t w)) := by
      unfold g
      field_simp [(show 0<z+t w by positivity).ne']
    calc
      M^2/piR = ((M/piR)^2)*piR := by field_simp [hpiR.ne']
      _ = ∫ w,(z+t w)*g w^2 ∂ν := by
        unfold piR stieltjes
        rw [←integral_const_mul]
        apply integral_congr_ae
        exact ht.mono fun w hw=>(he w hw).symm
      _ = ∫ w,(t w*u w^2+z*u w^2)+2*(t w*u w+z*u w)+(t w+z) ∂ν := by
        apply integral_congr_ae
        refine Eventually.of_forall fun w=>?_
        unfold u
        ring
      _ = _ := by
        have hA : Integrable (fun w=>t w*u w^2+z*u w^2) ν := htu₂.add (hu₂.const_mul z)
        have hB' : Integrable (fun w=>t w*u w+z*u w) ν := htu.add (hui.const_mul z)
        have hC : Integrable (fun w=>t w+z) ν := htI.add (integrable_const z)
        have hAB : Integrable (fun w=>(t w*u w^2+z*u w^2)+2*(t w*u w+z*u w)) ν :=
          hA.add (hB'.const_mul 2)
        rw [integral_add hAB hC,
          integral_add hA (hB'.const_mul 2),integral_const_mul,integral_add htu (hui.const_mul z),
          integral_add htu₂ (hu₂.const_mul z),integral_add htI (integrable_const z),
          integral_const_mul,integral_const_mul,hN,hu,integral_const,smul_eq_mul,hM]
        unfold d p q
        ring
  have hEq : M^2*(piR⁻¹-2-z/M)=k+2*d+q+z*p := by
    unfold k
    have hA : M^2*(piR⁻¹-2-z/M)=M^2/piR-2*M^2-z*M := by
      field_simp [hpiR.ne',hMp.ne']
    rw [hA,hEnergy]
    ring
  have hup : M^2/piR≤z*M+N := by
    have ht' : ∀ᵐ w ∂ν,0<z+t w := ht.mono fun w hw=>by positivity
    have h := weighted_cauchy ht' hiv (integrable_const 1) ?_
    · rw [hOne] at h
      simp_rw [one_pow,mul_one] at h
      rw [integral_add (integrable_const z) htI,integral_const,smul_eq_mul,hM,hN] at h
      exact (div_le_iff₀ hpiR).mpr (by simpa [piR,stieltjes,mul_comm] using h)
    · have hh : Integrable (fun w=>z+t w) ν := (integrable_const z).add htI
      simpa only [one_pow,mul_one] using hh
  refine ⟨hL,?_,?_⟩
  · change k*z/(z+L/k)≤M^2*(piR⁻¹-2-z/M)
    rw [hEq]
    exact complete_schur_variational hk hL hz hp hq hDq hLp
  · change M^2*(piR⁻¹-2-z/M)≤k
    rw [hEq]
    linarith only [hEnergy,hup]

end SKCold.Deficit
end
#print axioms SKCold.Deficit.stieltjes_reciprocal_jensen
