module
public import WeightedLiveSupport15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
namespace MatrixRealization
variable {T:ThreeData n I J}
def mass (R:MatrixRealization T) (j:Fin n):Measure (Vec n):=R.μ.withDensity (fun x=>ENNReal.ofReal (R.D j x))
theorem mass_local (R:MatrixRealization T) (j:Fin n):IsFiniteMeasureOnCompacts (R.mass j):=by
  refine ⟨fun {K} hk=>?_⟩
  rw [mass,withDensity_apply _ hk.measurableSet]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ (R.Dnon j))).mp ((R.Dlocal j).integrableOn_isCompact hk).2

theorem mass_test (R:MatrixRealization T) (j:Fin n) (f:Vec n→ℝ) (fs:ContDiff ℝ ∞ f) (fk:HasCompactSupport f):
    (wallCurrent T.V T.π (fun _:Fin 1=>X j) (fun _=>X j) (fun x=>(f x:ℂ)) T.A T.B).re=
      ∫x,f x ∂R.mass j:=by
  rw [R.represents j j (fun x=>(f x:ℂ)) (Complex.ofRealCLM.contDiff.comp fs) (fk.comp_left Complex.ofReal_zero)]
  have e:(∫x,(f x:ℂ)*R.M j j x ∂R.μ)=((∫x,R.D j x*f x ∂R.μ:ℝ):ℂ):=by
    rw [←integral_complex_ofReal];apply integral_congr_ae;filter_upwards [R.diagonal j] with x eq;rw [eq,Complex.ofReal_mul,mul_comm]
  rw [e,Complex.ofReal_re,mass,integral_withDensity_eq_integral_toReal_smul₀ (f:=fun x=>ENNReal.ofReal (R.D j x)) (ENNReal.measurable_ofReal.comp_aemeasurable (R.Dlocal j).aestronglyMeasurable.aemeasurable)
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)) f]
  simp only [ENNReal.toReal_ofReal (R.Dnon _ _),smul_eq_mul]

/-- Every actual diagonal-mass support point lies in the original variety
and at a simultaneous pair of genuine maximizing ties. Rows vanishing
identically have been removed, including repeated equal rows. -/
theorem support_contact (R:MatrixRealization T) (j:Fin n):(R.mass j).support⊆contactLocus T.V T.A T.B:=by
  letI := R.mass_local j
  intro x hx;by_contra out
  obtain ⟨f,fs,fk,s,_,pos⟩:=support_test (R.mass j) hx ((contactLocus_closed (StrictCone.prime_usual_closed T.prime) T.A T.B).isOpen_compl.mem_nhds out)
  have zero:=live_support_test T.prime T.upper T.π (fun _:Fin 1=>X j) (fun _=>X j) T.A T.B (fun x=>(f x:ℂ))
    (Complex.continuous_ofReal.comp fs.continuous) (fk.comp_left Complex.ofReal_zero) ((closure_mono (fun x (hx:(f x:ℂ)≠0)=>(show f x≠0 from fun eq=>hx (by simp [eq])))).trans s)
  rw [←R.mass_test j f fs fk,zero,Complex.zero_re] at pos
  exact lt_irrefl _ pos

theorem support_restrict (R:MatrixRealization T) (j:Fin n) (U:Set (Vec n)):
    ((R.mass j).restrict U).support⊆(R.mass j).support:=by
  intro x hx
  rw [Measure.mem_support_iff_forall] at hx ⊢
  intro O mem;exact (hx O mem).trans_le (Measure.restrict_le_self O)
end MatrixRealization
end EAC.ResultI.Weighted15.Fan
end
