module
public import WeightedShellAffine15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace EAC.ResultI.Weighted15
variable {X:Type*} [MeasurableSpace X]

theorem weighted_push_symmetry (μ:Measure X) {A:X→X} (ha:Measurable A) {q:ℝ≥0∞}
    (qa:μ.map A=q • μ) (f:X→ℝ≥0∞) (mf:Measurable f) (fi:∀x,f (A x)=f x):
    (μ.withDensity f).map A=q • (μ.withDensity f):=by
  rw [←withDensity_smul_measure,←qa]
  ext1 s hs
  rw [Measure.map_apply ha hs,withDensity_apply _ (ha hs),withDensity_apply _ hs,setLIntegral_map hs mf ha]
  simp [fi]

def shellCell:Set (ℝ×ℝ):=Icc 0 1 ×ˢ Icc 0 1

theorem shell_cell_meas:MeasurableSet shellCell:=measurableSet_Icc.prod measurableSet_Icc

theorem shell_cell_one:(volume:Measure (ℝ×ℝ)) shellCell=1:=by
  change ((volume:Measure ℝ).prod volume) (Icc 0 1 ×ˢ Icc 0 1)=1
  rw [Measure.prod_prod];simp [Real.volume_Icc]

def shellCellWeight (β:ℝ):(ℝ×ℝ)→ℝ≥0∞ := shellCell.indicator (shellDensity (-β))

theorem shell_cell_weight (β:ℝ):Measurable (shellCellWeight β):=(shell_density_meas _).indicator shell_cell_meas

theorem shell_cell_normal (β:ℝ): (∫⁻p,shellCellWeight β p ∂volume.withDensity (shellDensity β))=1:=by
  rw [lintegral_withDensity_eq_lintegral_mul _ (shell_density_meas _) (shell_cell_weight _)]
  have e:shellDensity β*shellCellWeight β=shellCell.indicator (fun _=>1):=by
    funext p;by_cases hp:p∈shellCell <;> simp [shellCellWeight,hp,shell_density_cancel]
  rw [e,lintegral_indicator shell_cell_meas,lintegral_const,Measure.restrict_apply_univ,one_mul,shell_cell_one]

def shellAngularMeasure (μ:Measure X) (β:ℝ) (Z:X→ℝ×ℝ) (Y:X→ℝ):Measure ℝ:=
  (μ.withDensity (fun x=>shellCellWeight β (Z x))).map Y

/-- A single canonical angular measure represents *all* bounded positive angular
weights. Brackets are not a family of unrelated choices of Haar constant. -/
theorem angular_bracket (μ:Measure X) (β:ℝ) (Z:X→ℝ×ℝ) (Y:X→ℝ)
    (mz:Measurable Z) (my:Measurable Y) [IsFiniteMeasureOnCompacts (μ.map Z)]
    (T D:ℝ→X→X) (mt:∀u,Measurable (T u)) (md:∀u,Measurable (D u))
    (it:∀u,μ.map (T u)=μ)
    (id:∀c,μ.map (D c)=ENNReal.ofReal (Real.exp (-(1+β)*c)) • μ)
    (ty:∀u x,Y (T u x)=Y x) (dy:∀u x,Y (D u x)=Y x)
    (tz:∀u x,Z (T u x)=timeTranslation u (Z x))
    (dz:∀c x,Z (D c x)=radialDilation c (Z x))
    (ψ:ℝ→ℝ≥0∞) (hψ:Measurable ψ) (bound:∃b:ℝ≥0,∀y,ψ y≤(b:ℝ≥0∞)):
    (μ.withDensity (ψ ∘ Y)).map Z =
      (∫⁻y,ψ y ∂shellAngularMeasure μ β Z Y) • volume.withDensity (shellDensity β) := by
  let M:=μ.withDensity (ψ ∘ Y)
  have fm:=hψ.comp my
  obtain ⟨b,hb⟩:=bound
  have le:M≤(b:ℝ≥0∞) • μ:=by
    rw [←withDensity_const];exact withDensity_mono (ae_of_all μ fun x=>hb _)
  letI :IsFiniteMeasureOnCompacts (M.map Z):=⟨fun K hk=>by
    have ub: M.map Z K≤((b:ℝ≥0∞) • μ).map Z K:=(Measure.map_mono le mz) K
    rw [Measure.map_smul _ mz.aemeasurable,Measure.smul_apply] at ub
    exact ub.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hk.measure_lt_top)⟩
  have inv (u:ℝ):(M.map Z).map (timeTranslation u)=M.map Z:=by
    have m:Measurable (timeTranslation u):=by fun_prop [timeTranslation]
    rw [Measure.map_map m mz,show (timeTranslation u) ∘ Z=Z ∘ T u from funext fun x=>(tz u x).symm,←Measure.map_map mz (mt u)]
    have e:=weighted_push_symmetry μ (mt u) (q:=1) (by simpa using it u) _ fm (fun x=>congrArg ψ (ty u x))
    rw [one_smul] at e;rw [show M.map (T u)=M from e]
  have sc (u:ℝ):(M.map Z).map (radialDilation u)=ENNReal.ofReal (Real.exp (-(1+β)*u)) • M.map Z:=by
    have m:Measurable (radialDilation u):=by fun_prop [radialDilation]
    rw [Measure.map_map m mz,show (radialDilation u) ∘ Z=Z ∘ D u from funext fun x=>(dz u x).symm,←Measure.map_map mz (md u)]
    have e:=weighted_push_symmetry μ (md u) (id u) _ fm (fun x=>congrArg ψ (dy u x))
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
