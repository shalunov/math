module
public import WeightedComplexRepresentation15
public import WeightedPolarPositivity15
public import WeightedWallRemoval15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial CompactlySupportedContinuousMap
open scoped Classical ComplexConjugate CompactlySupported
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- An actual order-zero current on the singular threefold, in a single
finite background measure. Diagonals, every polarized entry, minor bounds,
weak closedness and action on all C∞ compact tests refer to the same object. -/
structure MatrixRealization (T:ThreeData n I J) where
  μ:Measure (Vec n)
  finite:IsFiniteMeasure μ
  D:Fin n→Vec n→ℝ
  M:Fin n→Fin n→Vec n→ℂ
  Dnon:∀i x,0≤D i x
  Dlocal:∀i,LocallyIntegrable (D i) μ
  Mlocal:∀i j,LocallyIntegrable (M i j) μ
  diagonal:∀i,∀ᵐ x ∂μ,M i i x=(D i x:ℂ)
  minor:∀i j,∀ᵐ x ∂μ,‖M i j x‖^2≤D i x*D j x
  represents:∀i j (f:Vec n→ℂ),Smooth f→HasCompactSupport f→
    wallCurrent T.V T.π (fun _:Fin 1=>X i) (fun _=>X j) f T.A T.B=∫x,f x*M i j x ∂μ
  closed:∀j (f:Vec n→ℂ),Smooth f→HasCompactSupport f→(∑i,∫x,dz i f x*M i j x ∂μ)=0

theorem ThreeData.realized (T:ThreeData n I J) (U:Ultrafilter ℕ) (late:(U:Filter ℕ)≤atTop):Nonempty (MatrixRealization T):=by
  obtain ⟨μ,fin,D,_,pos,dl,val⟩:=T.std_bank U late
  have rep:=T.represents_wallCurrent U late μ D dl val
  refine ⟨⟨μ,fin,fun i=>D (.inl i),polarEntry D,fun i=>pos _,fun i=>dl _,polarEntry_local μ D dl,T.density_diagonal U μ D dl val,T.density_minor U μ D pos dl val,rep,?_⟩⟩
  intro j f fs fc
  have h (i):=rep i j (dz i f) (dz_smooth i fs) (compact_dz i _ fc)
  simpa only [h] using wall_current_dz_closed T.prime T.upper T.π T.closed j f fs fc T.A T.B

end EAC.ResultI.Weighted15.Fan
end
