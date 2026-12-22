module
public import StrictActualWallCurvature16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Weighted15.Fan EAC.Tropical Toric16.General16 Ordinary16 Normal14 Density
variable {n d e:ℕ} {W:Set (Point (n+1))}{L:Layout W d}{S:Set (Vec (n+1))}
theorem EntryMeans.rows {p:ℕ}{U:Ultrafilter ℕ}{V:Set (Vec (p+1))}{π:Vec (p+1)→Vec 3}{F:ℝ→FourField (p+1)}
    (pr:ClosedPrime V)(up:¬AtLeast V id 4)(cl:CycleClosed V π)(bc:∀ε>0,BiClosed (F ε))
    (μ:Measure (Vec (p+1)))(M:Fin (p+1)→Fin (p+1)→Vec (p+1)→ℂ){c:ℂ}(cn:c≠0)
    (R:EntryMeans U V π F (matrixAction μ M c)):∀j,RowClosed μ (fun i=>M i j):=by
  intro j f fs fc
  let J:=fun i s=>fourEntry V π (F (Real.exp (-s))) i j (dz i f)
  have it i a b:IntervalIntegrable (J i) volume a b:=R.integ i j _ (dz_smooth _ fs).continuous (compact_dz _ _ fc) _ _
  have hl:=tendsto_finsetSum Finset.univ fun i _=>R.lim i j (dz i f) (dz_smooth _ fs).continuous (compact_dz _ _ fc)
  have z k:(∑i,complexMean (J i) ((k:ℝ)+1))=0:=by
    rw [←complexMean_sum _ _ (fun i=>it i ..)]
    have h:(fun s=>∑i,J i s)=0:=by funext s;exact fourEntry_closed pr up cl (bc _ (Real.exp_pos _)) j f fs fc
    rw [h];simp [complexMean]
  have eq:(∑i,matrixAction μ M c i j (dz i f))=0:=tendsto_nhds_unique hl (tendsto_const_nhds.congr (fun k=>(z k).symm))
  simp only [matrixAction,←Finset.mul_sum,mul_eq_zero,cn,false_or] at eq;exact eq
theorem Catalogue.off_wall {U:Ultrafilter ℕ}(C:Catalogue L)(m:Model W e)(ih:Fin d)(late:(U:Filter ℕ)≤atTop)
    (simple:Set.InjOn (fun f:Cut d=>f.ker) C.walls)
    (pr:ClosedPrime S)(up:¬AtLeast S id 3)(cone:∀x∈S,∀c:ℂ,c≠0→c • x∈S)(no:¬OrdinarySheet W S)
    {π:Vec (n+1)→L[ℂ]Vec 2}(B:TraceBank S π)(cl:CycleClosed (cylinder S) (cylProjection π))
    (A:Rows 2 (n+1)){j:Branch d (n+1)}(jf:j∈L.jets)(jp:j.range=(realRows A).ker)(v:Rate (n+1))
    (μ:Measure (Vec ((n+1)+1)))(M:Fin ((n+1)+1)→Fin ((n+1)+1)→Vec ((n+1)+1)→ℂ)(li:∀i j,LocallyIntegrable (M i j) μ)
    (D:Fin ((n+1)+1)→Vec ((n+1)+1)→ℝ)(ld:∀i,LocallyIntegrable (D i) μ)(dg:∀i,∀ᵐx ∂μ,M i i x=(D i x:ℂ))
    (pos:∀i j,∀ᵐx ∂μ,0≤D i x ∧ 0≤D j x ∧ ‖M i j x‖^2≤D i x*D j x){c:ℂ}(cn:c≠0)
    (R:EntryMeans U (cylinder S) (cylProjection π) (C.displacedField A v) (matrixAction μ M c)):
    ZeroWallCurvature μ (D 0) ∧ ∀j,RowClosed (μ.restrict {x|timeIm x≠0}) (fun i=>M i j):=by
  have bc ε(ep:0<ε):BiClosed (C.displacedField A v ε):=
    ordinary_biclosed C m ih simple _ _ _ ((nrKernel_smooth ε).of_le (by simp)) _ (fullKernel_compact _ ep) (fullKernel_smooth ..) _
  have z:=R.zero_curvature (cylinder_prime pr) (cylinder_dim_upper up) cl bc late μ M li (D 0) (dg 0) cn
    (fun f fs fc=>C.zero_wall m ih simple pr up cone no B cl A jf jp v f fs fc)
  exact ⟨z,off_wall_matrix_closed μ M D li ld (R.rows (cylinder_prime pr) (cylinder_dim_upper up) cl bc μ M cn) dg pos z⟩
end EAC.ResultI.StrictCone.Newton16
end
