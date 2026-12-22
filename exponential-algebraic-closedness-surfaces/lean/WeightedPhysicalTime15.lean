module
public import WeightedPhysicalHit15
public import WeightedMatrixLocus15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Fan
variable {n m:ℕ} {I:Type} {J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def slopeCost (p:I→Fin m→ℚ) (v:Fin m→ℝ) (i j:I):ℝ:=
  ‖speedCLM (p i)-speedCLM (p j)‖ / |rowSpeed p v i-rowSpeed p v j|
def velocityBound (p:I→Fin m→ℚ) (v:Fin m→ℝ):ℝ:=∑i,∑j,slopeCost p v i j
theorem slopeCost_nonneg (p:I→Fin m→ℚ) (v:Fin m→ℝ) (i j:I):0≤slopeCost p v i j:=div_nonneg (norm_nonneg _) (abs_nonneg _)
theorem slopeCost_le (p:I→Fin m→ℚ) (v:Fin m→ℝ) (i j:I):slopeCost p v i j≤velocityBound p v:=by
  exact le_trans (Finset.single_le_sum (fun a _=>slopeCost_nonneg p v i a) (Finset.mem_univ j))
    (Finset.single_le_sum (fun i _=>Finset.sum_nonneg (fun j _=>slopeCost_nonneg p v i j)) (Finset.mem_univ i))

/-- Support bounds the physical imaginary time by the imaginary part of
the moving block ONLY, uniformly on all diagonal masses. -/
theorem time_bound {S:Set (Vec n)} (e:Fin m→Fin n) (p:I→Fin m→ℚ) (v:Fin m→ℝ) (ds:distinctSpeeds p v)
    (B:J→Vec n→L[ℂ]ℂ) (y:Vec (n+1))
    (hit:y∈contactLocus (cylinder S) (displace (blockRow e p) (rowSpeed p v)) (displace B 0)):
    |timeIm y|≤velocityBound p v * ‖fun j=>(tailVec y (e j)).im‖:=by
  obtain ⟨_,i,j,k,l,diff,_,eq,_⟩:=physical_hit e p v ds B y hit
  let g:=speedCLM (p i)-speedCLM (p j)
  let w:=fun o:Fin m=>(tailVec y (e o)).im
  let d:=rowSpeed p v i-rowSpeed p v j
  have dp:0 < |d|:=abs_pos.mpr (sub_ne_zero.mpr diff)
  have ev:g w= -(d*(timeIm y)):=by
    simp only [score,blockRow_eval] at eq
    change speedCLM (p i) w-speedCLM (p j) w= -((rowSpeed p v i-rowSpeed p v j)*(y 0).im)
    rw [speedCLM_eval,speedCLM_eval];dsimp only [w];nlinarith
  have low: |timeIm y|≤slopeCost p v i j * ‖w‖:=by
    have bd:=g.le_opNorm w
    rw [Real.norm_eq_abs,ev,abs_neg,abs_mul] at bd
    change |timeIm y|≤(‖g‖/|d|)*‖w‖
    rw [div_mul_eq_mul_div,le_div_iff₀ dp,mul_comm];exact bd
  exact low.trans (mul_le_mul_of_nonneg_right (slopeCost_le p v i j) (norm_nonneg _))

theorem supported_time_bound {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (P:Fin 2→Normal14.BP n) (dom:Dominant S (fun x i=>eval x (P i)))
    (e:Fin m→Fin n) (p:I→Fin m→ℚ) (v:Fin m→ℝ) (ds:distinctSpeeds p v) (B:J→Vec n→L[ℂ]ℂ)
    (R:MatrixRealization (displacedThree pr up P dom (blockRow e p) B (rowSpeed p v) 0))
    (j:Fin (n+1)) (U:Set (Vec (n+1))) (y) (hy:y∈((R.mass j).restrict U).support):
    |timeIm y|≤velocityBound p v * ‖fun k=>(tailVec y (e k)).im‖:=
  time_bound e p v ds B y (R.support_contact j (R.support_restrict j U hy))
end EAC.ResultI.Weighted15.Fan
end
