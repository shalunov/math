module
public import SKColdWindingConvolution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
namespace SKCold.Winding

def freeProfile (Γ : ℝ) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((-2*Γ)*t))

def physicalFree (Γ h : ℝ) : ℤ → ℝ≥0∞ := symmetricSample h (freeProfile Γ)
def physicalBath (K : ℝ → ℝ) (h : ℝ) : ℤ → ℝ≥0∞ := symmetricSample h (ENNReal.ofReal ∘ K)

def physicalRenewal (Γ : ℝ) (K : ℝ → ℝ) (h : ℝ) : ℤ → ℝ≥0∞ :=
  renewalKernel (physicalFree Γ h) (latticeConv (physicalBath K h) (physicalFree Γ h))

theorem freeProfile_anti {Γ : ℝ} (hΓ : 0<Γ) : Antitone (freeProfile Γ) := by
  intro s t hst
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left hst (by linarith)

theorem halfFreeMass {Γ : ℝ} (hΓ : 0<Γ) :
    (∫⁻ x in Ici 0,freeProfile Γ x)=ENNReal.ofReal (1/(2*Γ)) := by
  have hneg : -2*Γ<0 := by linarith
  have hi : IntegrableOn (fun x : ℝ => Real.exp ((-2*Γ)*x)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_Ioi hneg 0)
  unfold freeProfile
  rw [←ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => (Real.exp_pos _).le),
    integral_Ici_eq_integral_Ioi,integral_exp_mul_Ioi hneg,mul_zero,Real.exp_zero]
  congr 1
  field_simp

theorem halfBathMass {K : ℝ → ℝ} (hI : Integrable K) (he : Function.Even K)
    (hn : ∀ t,0≤K t) :
    (∫⁻ x in Ici 0,ENNReal.ofReal (K x)) = ENNReal.ofReal ((∫ x,K x)/2) := by
  have h1 : (∫ x in Iic 0, K x)=(∫ x in Ioi 0,K x) := by
    have he' (x : ℝ) : K (-x)=K x := he x
    simpa only [he',neg_zero] using integral_comp_neg_Iic (0:ℝ) K
  have h2 := integral_add_compl (f := K) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) hI
  rw [compl_Ioi,h1] at h2
  rw [←ofReal_integral_eq_lintegral_ofReal hI.integrableOn (Eventually.of_forall hn),
    integral_Ici_eq_integral_Ioi]
  congr 1
  linarith

theorem physicalFree_mass {Γ h : ℝ} (hΓ : 0<Γ) (hh : 0<h) :
    mass (physicalFree Γ h) ≤ ENNReal.ofReal (Γ⁻¹+h) := by
  refine (symmetricSample_mass hh ((freeProfile_anti hΓ).antitoneOn (Ici 0))).trans_eq ?_
  rw [halfFreeMass hΓ]
  have h2 : (2:ℝ)*(1/(2*Γ))=Γ⁻¹ := by field_simp
  have nn : 0≤(2:ℝ) := by norm_num
  have ni : 0≤Γ⁻¹ := inv_nonneg.mpr hΓ.le
  simp only [freeProfile,mul_zero,Real.exp_zero,ENNReal.ofReal_one,mul_one]
  rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul nn,h2,←ENNReal.ofReal_add hh.le ni,add_comm]

theorem physicalBath_mass {K : ℝ → ℝ} {h : ℝ} (hh : 0<h) (hI : Integrable K)
    (he : Function.Even K) (hn : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) :
    mass (physicalBath K h) ≤ ENNReal.ofReal ((∫ x,K x)+h*K 0) := by
  have hm' : AntitoneOn (ENNReal.ofReal ∘ K) (Ici (0:ℝ)) :=
    fun _ hx _ hy hxy => ENNReal.ofReal_le_ofReal (hm hx hy hxy)
  refine (symmetricSample_mass hh hm').trans_eq ?_
  have h1 : 0≤∫ x,K x := integral_nonneg hn
  rw [show (∫⁻ x in Ici 0,(ENNReal.ofReal ∘ K) x)=_ from halfBathMass hI he hn]
  have h2 : (2:ℝ)*((∫ x,K x)/2)=∫ x,K x := by ring
  change ENNReal.ofReal h*ENNReal.ofReal (K 0)+2*ENNReal.ofReal ((∫ x,K x)/2)=_
  rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),h2,
    ←ENNReal.ofReal_mul hh.le,←ENNReal.ofReal_add (mul_nonneg hh.le (hn 0)) h1,add_comm]

/-- A single strict contraction ratio works uniformly for every sufficiently
fine sampled physical mesh. Both source masses carry the ordinary h factor. -/
theorem physical_strict_mesh_margin {Γ : ℝ} (hΓ : 0<Γ) {K : ℝ → ℝ}
    (hI : Integrable K) (he : Function.Even K) (hn : ∀ t,0≤K t)
    (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ) :
    ∃ h₀ : ℝ, 0<h₀ ∧ h₀≤1 ∧ ∃ A ρ : ℝ≥0∞, A≠∞ ∧ ρ<1 ∧
      ∀ h : ℝ, 0<h → h≤h₀ →
        mass (physicalFree Γ h)≤A ∧
        mass (latticeConv (physicalBath K h) (physicalFree Γ h))≤ρ := by
  let χ := ∫ t,K t
  have hχ : 0≤χ := integral_nonneg hn
  have hProd : (Γ⁻¹+0)*(χ+0)<1 := by
    simp only [add_zero,inv_mul_eq_div]
    exact (div_lt_one hΓ).mpr hs
  have hC : Continuous (fun x : ℝ => (Γ⁻¹+x)*(χ+x)) := by fun_prop
  have hv := hC.continuousAt (x := (0:ℝ))
  have ho : {e : ℝ | (Γ⁻¹+e)*(χ+e)<1} ∈ 𝓝 0 :=
    hv.preimage_mem_nhds (gt_mem_nhds hProd)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp ho
  let e := ε/2
  have he0 : 0<e := by dsimp [e]; linarith
  have heM : (Γ⁻¹+e)*(χ+e)<1 := hsub (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he0]
    dsimp [e];linarith)
  let h₀ := min 1 (e/(K 0+1))
  have hp : 0<K 0+1 := by linarith [hn 0]
  have h₀p : 0<h₀ := lt_min zero_lt_one (div_pos he0 hp)
  refine ⟨h₀,h₀p,min_le_left _ _,ENNReal.ofReal (Γ⁻¹+e),
    ENNReal.ofReal ((Γ⁻¹+e)*(χ+e)),ENNReal.ofReal_ne_top,
    (by simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr heM),?_⟩
  intro h hh hh0
  have hb : h≤e/(K 0+1) := hh0.trans (min_le_right _ _)
  have hp' : h*(K 0+1)≤e := (le_div_iff₀ hp).mp hb
  have hk : h*K 0≤e := by linarith
  have hhE : h≤e := by nlinarith [mul_nonneg hh.le (hn 0)]
  have hF := (physicalFree_mass hΓ hh).trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl hhE))
  have hB := (physicalBath_mass hh hI he hn hm).trans
    (ENNReal.ofReal_le_ofReal (add_le_add le_rfl hk))
  refine ⟨hF,?_⟩
  rw [mass_latticeConv,mul_comm,ENNReal.ofReal_mul (add_nonneg (inv_nonneg.mpr hΓ.le) he0.le)]
  exact mul_le_mul' hF hB

end SKCold.Winding
end

#print axioms SKCold.Winding.halfFreeMass
#print axioms SKCold.Winding.halfBathMass
#print axioms SKCold.Winding.physical_strict_mesh_margin
