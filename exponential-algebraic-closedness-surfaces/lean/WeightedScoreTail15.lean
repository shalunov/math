module
public import WeightedProductDisplacement15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def scoreMax (A:I→Vec n→L[ℂ]ℂ) (x:Vec n):ℝ:=Finset.univ.sup' Finset.univ_nonempty (fun i=>(A i x).im)
def pairGap (A:I→Vec n→L[ℂ]ℂ) (i j:I) (x:Vec n):ℝ:=scoreMax A x-min (A i x).im (A j x).im
theorem le_scoreMax (A:I→Vec n→L[ℂ]ℂ) (i:I) (x:Vec n):(A i x).im≤scoreMax A x:=
  Finset.le_sup' (fun k=>(A k x).im) (Finset.mem_univ i)
theorem pairGap_nonneg (A:I→Vec n→L[ℂ]ℂ) (i j:I) (x:Vec n):0≤pairGap A i j x:=
  sub_nonneg.mpr ((min_le_left ..).trans (le_scoreMax A i x))
theorem pairGap_cont (A:I→Vec n→L[ℂ]ℂ) (i j:I):Continuous (pairGap A i j):=
  (Continuous.finset_sup'_apply Finset.univ_nonempty (fun k _=>Complex.continuous_im.comp (A k).continuous)).sub
    ((Complex.continuous_im.comp (A i).continuous).min (Complex.continuous_im.comp (A j).continuous))
theorem pairGap_zero (A:I→Vec n→L[ℂ]ℂ) (i j:I) (x:Vec n):pairGap A i j x=0 ↔
   (A i x).im=scoreMax A x ∧ (A j x).im=scoreMax A x:=by
  rw [pairGap,sub_eq_zero];constructor
  · intro eq;exact ⟨le_antisymm (le_scoreMax A i x) (eq.trans_le (min_le_left ..)),le_antisymm (le_scoreMax A j x) (eq.trans_le (min_le_right ..))⟩
  · rintro ⟨e,f⟩;rw [e,f,min_self]

theorem score_exp_tail (A:I→Vec n→L[ℂ]ℂ) (i j:I) {ε:ℝ} (ep:0<ε) (x:Vec n):
    pairWeight (imaginary A) ε x i j≤Real.exp (-pairGap A i j x/ε)/(2*ε):=by
  obtain ⟨k,_,maxi⟩:=Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k=>(A k x).im)
  change scoreMax A x=(A k x).im at maxi
  by_cases ord:(A i x).im≤(A j x).im
  · apply pair_tail _ ep x i j k
    change (A i x).im+(scoreMax A x-min _ _)≤(A k x).im;rw [min_eq_left ord,maxi];linarith
  · rw [show pairWeight (imaginary A) ε x i j=pairWeight (imaginary A) ε x j i by unfold pairWeight;rw [mul_comm]]
    apply pair_tail _ ep x j i k
    change (A j x).im+(scoreMax A x-min _ _)≤(A k x).im;rw [min_eq_right (le_of_not_ge ord),maxi];linarith

/-- Uniform O(ε) tail once the combined score gap is bounded below,
retaining both ε^{-1} Hessian normalizations. -/
theorem mixed_score_tail (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (i j:I) (k l:J)
    {d ε:ℝ} (dp:0<d) (ep:0<ε) (x:Vec n) (gap:d≤pairGap A i j x+pairGap B k l x):
    ‖mixedWeight A B ε ε x i j k l‖≤(6/d^3)*ε:=by
  have ab:=mul_le_mul (score_exp_tail A i j ep x) (score_exp_tail B k l ep x) (pairWeight_nonneg _ ep ..) (div_nonneg (Real.exp_pos _).le (by positivity))
  have main:pairWeight (imaginary A) ε x i j*pairWeight (imaginary B) ε x k l≤ Real.exp (-(d/ε))/(4*ε^2):=by
    refine ab.trans ?_; rw [div_mul_div_comm,←Real.exp_add,show 2*ε*(2*ε)=4*ε^2 by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr;rw [←add_div,←neg_div];exact div_le_div_of_nonneg_right (by linarith) ep.le
  have m:=Real.pow_div_factorial_le_exp (d/ε) (div_nonneg dp.le ep.le) 3
  norm_num at m
  rw [mixedWeight,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (pairWeight_nonneg _ ep ..),abs_of_nonneg (pairWeight_nonneg _ ep ..)]
  norm_num
  have red:Real.exp (-(d/ε))/(4*ε^2)≤6/d^3*ε:=by
    have mg:d^3≤(6*Real.exp (d/ε))*ε^3:=by
      field_simp at m
      nlinarith [m]
    have sub:1/Real.exp (d/ε)≤(6*ε^3)/d^3:=(div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr (by nlinarith)
    rw [Real.exp_neg,←one_div]
    refine (div_le_div_of_nonneg_right sub (by positivity : 0≤4*ε^2)).trans ?_
    field_simp; nlinarith [pow_pos ep 3]
  nlinarith [pairWeight_nonneg (imaginary A) ep x i j,pairWeight_nonneg (imaginary B) ep x k l,mul_nonneg (pairWeight_nonneg (imaginary A) ep x i j) (pairWeight_nonneg (imaginary B) ep x k l)]
end EAC.ResultI.Weighted15.Fan
end
