module
public import WeightedAngularMeasure15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace EAC.ResultI.Weighted15
variable {X:Type*} [MeasurableSpace X]

theorem weighted_push_symmetry_ae (μ:Measure X) {A:X→X} (ha:Measurable A) {q:ℝ≥0∞}
    (qa:μ.map A=q • μ) (f:X→ℝ≥0∞) (mf:Measurable f) (fi:∀ᵐ x ∂μ,f (A x)=f x):
    (μ.withDensity f).map A=q • (μ.withDensity f):=by
  rw [←withDensity_smul_measure,←qa]
  ext1 s hs
  rw [Measure.map_apply ha hs,withDensity_apply _ (ha hs),withDensity_apply _ hs,setLIntegral_map hs mf ha]
  apply lintegral_congr_ae;exact ae_restrict_of_ae (fi.mono fun x hx=>hx.symm)

theorem angular_bracket_ae (μ:Measure X) (β:ℝ) (Z:X→ℝ×ℝ) (Y:X→ℝ)
    (mz:Measurable Z) (my:Measurable Y) [IsFiniteMeasureOnCompacts (μ.map Z)]
    (T D:ℝ→X→X) (mt:∀u,Measurable (T u)) (md:∀u,Measurable (D u))
    (it:∀u,μ.map (T u)=μ)
    (id:∀c,μ.map (D c)=ENNReal.ofReal (Real.exp (-(1+β)*c)) • μ)
    (ty:∀u,∀ᵐ x ∂μ,Y (T u x)=Y x) (dy:∀u,∀ᵐ x ∂μ,Y (D u x)=Y x)
    (tz:∀u,∀ᵐ x ∂μ,Z (T u x)=timeTranslation u (Z x))
    (dz:∀c,∀ᵐ x ∂μ,Z (D c x)=radialDilation c (Z x))
    (ψ:ℝ→ℝ≥0∞) (hψ:Measurable ψ) (bound:∃b:ℝ≥0,∀y,ψ y≤(b:ℝ≥0∞)):
    (μ.withDensity (ψ ∘ Y)).map Z =
      (∫⁻y,ψ y ∂shellAngularMeasure μ β Z Y) • volume.withDensity (shellDensity β) := by
  let M:=μ.withDensity (ψ ∘ Y)
  have fm:=hψ.comp my
  have ac:M≪μ:=withDensity_absolutelyContinuous _ _
  obtain ⟨b,hb⟩:=bound
  have le:M≤(b:ℝ≥0∞) • μ:=by
    rw [←withDensity_const];exact withDensity_mono (ae_of_all μ fun x=>hb _)
  letI :IsFiniteMeasureOnCompacts (M.map Z):=⟨fun K hk=>by
    have ub: M.map Z K≤((b:ℝ≥0∞) • μ).map Z K:=(Measure.map_mono le mz) K
    rw [Measure.map_smul _ mz.aemeasurable,Measure.smul_apply] at ub
    exact ub.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hk.measure_lt_top)⟩
  have inv (u:ℝ):(M.map Z).map (timeTranslation u)=M.map Z:=by
    have m:Measurable (timeTranslation u):=by fun_prop [timeTranslation]
    rw [Measure.map_map m mz,Measure.map_congr (μ:=M) (ac.ae_le ((tz u).mono fun x hx=>hx.symm) : (timeTranslation u) ∘ Z=ᵐ[M] Z ∘ T u),←Measure.map_map mz (mt u)]
    have e:=weighted_push_symmetry_ae μ (mt u) (q:=1) (by simpa using it u) _ fm ((ty u).mono fun x hx=>congrArg ψ hx)
    rw [one_smul] at e;rw [show M.map (T u)=M from e]
  have sc (u:ℝ):(M.map Z).map (radialDilation u)=ENNReal.ofReal (Real.exp (-(1+β)*u)) • M.map Z:=by
    have m:Measurable (radialDilation u):=by fun_prop [radialDilation]
    rw [Measure.map_map m mz,Measure.map_congr (μ:=M) (ac.ae_le ((dz u).mono fun x hx=>hx.symm) : (radialDilation u) ∘ Z=ᵐ[M] Z ∘ D u),←Measure.map_map mz (md u)]
    have e:=weighted_push_symmetry_ae μ (md u) (id u) _ fm ((dy u).mono fun x hx=>congrArg ψ hx)
    change (M.map (D u)).map Z=_;rw [show M.map (D u)=_ from e,Measure.map_smul _ mz.aemeasurable]
  obtain ⟨c,eq⟩:=affine_shell_density (M.map Z) β inv sc
  have coeff:(∫⁻y,ψ y ∂shellAngularMeasure μ β Z Y)=(c:ℝ≥0∞):=by
    change (∫⁻y,ψ y ∂(μ.withDensity ((shellCellWeight β) ∘ Z)).map Y)=(c:ℝ≥0∞)
    rw [lintegral_map hψ my]
    change (∫⁻x,(ψ ∘ Y) x ∂μ.withDensity ((shellCellWeight β) ∘ Z))=_
    rw [lintegral_withDensity_eq_lintegral_mul _ ((shell_cell_weight β).comp mz) fm]
    calc
      _=∫⁻ p,shellCellWeight β p ∂M.map Z:=by
        rw [lintegral_map (shell_cell_weight β) mz]
        change _=∫⁻x,((shellCellWeight β) ∘ Z) x ∂μ.withDensity (ψ ∘ Y)
        rw [lintegral_withDensity_eq_lintegral_mul _ fm ((shell_cell_weight β).comp mz),mul_comm]
      _=_:=by rw [eq,lintegral_smul_measure,shell_cell_normal];simp
  rw [coeff];exact eq
end EAC.ResultI.Weighted15
end

