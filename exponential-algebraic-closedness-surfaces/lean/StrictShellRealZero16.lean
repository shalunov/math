module
public import StrictShellContractions16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff
namespace EAC.ResultI.Weighted15.Shell16
variable {n:ℕ}
/-- For the true off-wall current, the shell calculation excludes any
positive displaced time-energy. This consumes exact angular product laws;
there is no assumption of a zero-energy Stokes identity here. -/
theorem real_time_zero {μ:Measure (Vec (n+1))}{M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ}
    (cl:∀j,RowClosed μ (fun i=>M i j))(li:∀i j,LocallyIntegrable (M i j) μ)
    (positive:∀ᵐx ∂μ,∀u,PositiveValue (rowForm (fun i j=>M i j x) u u))(ae:∀ᵐx ∂μ,x∈goodCylinder n)
    (w e:Fin n→ℕ)(a L:ℕ)(ap:0<a)(lp:0<L)(deg:∀i,w i*e i=L)(p:ℂ){ε:ℝ}(ep:0<ε)(shift β edge:ℝ)(bp:0<β)
    (σ:Fin 6→Measure ℝ)[∀i,IsFiniteMeasure (σ i)]
    (s:=spatialRadius e p ε a L shift)(l:=logLinear (timeIm (n:=n)))
    (se:s=spatialRadius e p ε a L shift := by rfl)(leq:l=logLinear (timeIm (n:=n)) := by rfl)
    (h:ContractionLaws μ M s timeReal l β σ)(support:∀i,σ i (Ioi 0)=0)(flat:σ 4 (Iio edge)=0)
    (pos:∀(q:ℚ)(S:Set ℝ),MeasurableSet S→0≤(q:ℝ)^2*(σ 0).real S+2*q*((σ 1).real S-(σ 2).real S)+(σ 3).real S)
    (F:=HermitianPair M l l)(fe:F=HermitianPair M l l:=by rfl)
    (fm:AEMeasurable F μ)
    (zm:AEMeasurable (fun x=>(shellZ s timeReal x,shellY s l x)) (posMeasure μ F))
    (joint:(posMeasure μ F).map (fun x=>(shellZ s timeReal x,shellY s l x))=(volume.withDensity (shellDensity β)).prod (σ 3)):
    F =ᵐ[μ] 0:=by
  subst s;subst l;subst F
  have zz:=contractions_vanish μ M (spatialRadius e p ε a L shift) timeReal (logLinear timeIm) β edge bp σ h support flat pos
      (fun χ η g cs es gs ck ek gk=>compact_shell_identities cl li positive ae w e a L ap lp deg p ep shift χ η g cs es gs ck ek gk)
  rw [zz,Measure.prod_zero] at joint
  have z:posMeasure μ (HermitianPair M (logLinear timeIm) (logLinear timeIm))=0:=(Measure.map_eq_zero_iff zm).mp joint
  have no:= (withDensity_eq_zero_iff (ENNReal.continuous_ofReal.aemeasurable.comp_aemeasurable fm)).mp z
  filter_upwards [positive,no] with x px hx
  have non:= (px (gradient (logLinear timeIm) x)).2
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) non
end EAC.ResultI.Weighted15.Shell16
end
