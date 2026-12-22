module
public import WeightedResidualCollapse15
public import WeightedResidualBound15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n r:ℕ}

theorem reorder_levi {I:Type*} [Fintype I] (h:I→I→I→I→ℂ):
    (∑l,∑j,∑k,∑i,h i j k l)=∑j,∑i,∑k,∑l,h i j k l:=by
  calc _=∑j,∑l,∑k,∑i,h i j k l:=Finset.sum_comm
       _=_:=by
        apply Finset.sum_congr rfl;intro j _
        calc _=∑k,∑l,∑i,h i j k l:=Finset.sum_comm
             _=∑k,∑i,∑l,h i j k l:=Finset.sum_congr rfl fun _ _=>Finset.sum_comm
             _=_:=Finset.sum_comm

theorem leviCoeff_smooth (i j:Fin n) {f:Vec n→ℂ} (sm:Smooth f):Smooth (leviCoeff i j f):=dz_smooth _ (db_smooth _ sm)
theorem leviCoeff_compact (i j:Fin n) {f:Vec n→ℂ} (hf:HasCompactSupport f):HasCompactSupport (leviCoeff i j f):=compact_dz _ _ (derivSlot_compact true j hf)

namespace Fan
variable {I:Type*} [Fintype I] [Nonempty I]
def residualFactor (T:Vec n→ℂ) (f:Vec n→ℂ) (i j:Fin n):Vec n→ℂ:=fun y=>leviCoeff i j f y*T y/4

/-- Actual residual plane current: summing a complex Hessian against the two
polynomial Jacobians collapses to the same physical Newton normal in both
banks. No individual matrix-component bound by 1/ε is used. -/
theorem action_residual_sum (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    (π:Vec n→Vec ((r+1)+1)) (p q:Fin r→MvPolynomial (Fin n) ℂ) (T f:Vec n→ℂ)
    (ts:Smooth T) (fs:Smooth f) (fc:HasCompactSupport f) (A:I→Vec n→L[ℂ]ℂ) {ε:ℝ} (ep:0<ε):
    leviAction S π p q T f (wall A ε)=∑j,∑i,∑a,∑b,cycleCoeff S π (residualBank (A a-A b) i p) (residualBank (A a-A b) j q)
      (fun y=>residualFactor T f i j y*(pairWeight (imaginary A) ε y a b:ℂ)):=by
  unfold leviAction;rw [reorder_levi]
  apply Finset.sum_congr rfl;intro j _;apply Finset.sum_congr rfl;intro i _
  let P:=fun (t:Fin n×Fin n)=>doubleBank i t.1 p
  let Q:=fun (t:Fin n×Fin n)=>doubleBank j t.2 q
  let G:=fun (t:Fin n×Fin n) y=>leviCoeff i j f y*T y*leviCoeff t.1 t.2 (wall A ε) y
  let M:=fun (t:I×I)=>residualBank (A t.1-A t.2) i p
  let N:=fun (t:I×I)=>residualBank (A t.1-A t.2) j q
  let W:=fun (t:I×I) y=>residualFactor T f i j y*(pairWeight (imaginary A) ε y t.1 t.2:ℂ)
  have compact:HasCompactSupport (leviCoeff i j f):=leviCoeff_compact _ _ fc
  have smooth:Smooth (leviCoeff i j f):=leviCoeff_smooth _ _ fs
  have h:=cycleCoeff_family S pr up π P Q G
    (fun t=>((smooth.mul ts).mul (leviCoeff_smooth _ _ (wall_smooth A ε))).continuous)
    (fun _=>compact.mul_right.mul_right) M N W
    (fun t=>(((smooth.mul ts).div_const (4:ℂ)).mul (pairWeight_smooth A ε t.1 t.2)).continuous)
    (fun t=>((compact.mul_right (f':=T)).mul_right (f':=fun _=>(4:ℂ)⁻¹)).mul_right)
  apply (by simpa only [Fintype.sum_prod_type,P,Q,G,M,N,W] using h : _)
  intro g u ag
  have z:=congrArg (fun c:ℂ=>(leviCoeff i j f (g u)*T (g u))*c) (jet_collapse A ep p q i j g u ag)
  simp only [Fintype.sum_prod_type,coeffForm,P,Q,G,M,N,W,residualFactor,Finset.mul_sum] at z ⊢
  calc _=∑k,∑l,leviCoeff i j f (g u)*T (g u)*(leviCoeff k l (wall A ε) (g u)*polyDet (doubleBank i k p) g u*conj (polyDet (doubleBank j l q) g u)):=by
         apply Finset.sum_congr rfl;intro k _;apply Finset.sum_congr rfl;intro l _;ring
       _= _:=z.trans (Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>by ring)))
end Fan
end EAC.ResultI.Weighted15
end
