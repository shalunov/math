module
public import WeightedPrescribedAtlas15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15
variable {n r:ℕ}

/-- Closedness of the integration current in the caller's own prescribed
dominant coordinates, including across singular/escaping fibers. -/
theorem prescribed_closed_coefficients (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id ((r+1)+1))
    (P:Fin (r+1)→Normal14.BP n) (dom:Dominant S (fun x i=>eval x (P i))):
    CycleClosed S (fun x i=>eval x (P i)):=by
  obtain ⟨D,nd,ng,atlas⟩:=prescribed_projection_atlas S pr up P dom
  let π:=fun (x:Vec n) i=>eval x (P i)
  let f:=aeval P D
  have eq (x:Vec n):eval x f=eval (π x) D:=comp_aeval_apply P (aeval x) D
  have nf:∃x∈S,eval x f≠0:=by simpa only [eq] using ng
  exact cycleClosed_of_stokes S pr up π (fun ψ sm hs p q=>singular_mixed_stokes S pr up π
    (continuous_pi fun i=>(P i).continuous_eval) f D nd nf (fun x _=>eq x) atlas ψ sm hs p q)
end EAC.ResultI.Weighted15
end
