module
public import WeightedFanPotential15
@[expose] public section
noncomputable section
open Filter Set Topology
open scoped Classical BigOperators
namespace EAC.ResultI.Weighted15.Fan
variable {I V:Type*} [Fintype I] [Nonempty I] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Ordered positive edge-pair coefficients of the Hessian of log-sum-exp.
Non-neighboring pairs are deliberately retained: they have exponentially
small mass off the common maximizing face. -/
def pairWeight (A:I→V→L[ℝ]ℝ) (ε:ℝ) (x:V) (i j:I):ℝ:=weights A ε x i*weights A ε x j/(2*ε)
theorem pairWeight_nonneg (A:I→V→L[ℝ]ℝ) {ε:ℝ} (ep:0<ε) (x:V) (i j:I):0≤pairWeight A ε x i j:=
  div_nonneg (mul_nonneg (weights_pos ..).le (weights_pos ..).le) (by positivity)

theorem pair_covariance (w a b:I→ℝ) (sw:∑i,w i=1):
    (∑i,∑j,(w i*w j)*((a i-a j)*(b i-b j)))=
      2*((∑i,w i*(a i*b i))-(∑i,w i*a i)*(∑i,w i*b i)):=by
  let X:=∑j,w j*a j
  let Y:=∑j,w j*b j
  let Z:=∑j,w j*(a j*b j)
  have inner (i):
      (∑j,(w i*w j)*((a i-a j)*(b i-b j)))=w i*(a i*b i)*1-w i*a i*Y-w i*b i*X+w i*Z:=by
    dsimp [X,Y,Z];nth_rw 1 [←sw]
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro j _;ring
  simp_rw [inner];simp only [mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,sw,one_mul]
  change Z-X*Y-Y*X+Z=2*(Z-X*Y);ring

theorem directional_d (A:I→V→L[ℝ]ℝ) {ε:ℝ} (ep:0<ε) (x v:V):
    HasFDerivAt (fun y=>mean A ε y v)
      (∑i,A i v • ((weights A ε x i/ε) • (A i-mean A ε x))) x:=by
  have h:=HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _=>(weights_d A ep x i).mul_const (A i v))
  simpa [mean,_root_.sum_apply,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using h

theorem hessian_pairs (A:I→V→L[ℝ]ℝ) {ε:ℝ} (ep:0<ε) (x u v:V):
    fderiv ℝ (fun y=>fderiv ℝ (potential A ε) y v) x u=
      ∑i,∑j,pairWeight A ε x i j*((A i u-A j u)*(A i v-A j v)):=by
  let w:=weights A ε x
  have cov:=pair_covariance w (fun i=>A i u) (fun i=>A i v) (weights_sum A ε x)
  have E:∀y,fderiv ℝ (potential A ε) y=mean A ε y:=fun y=>(potential_d A ep y).fderiv
  simp only [E,(directional_d A ep x v).fderiv,_root_.sum_apply,_root_.smul_apply,_root_.sub_apply,smul_eq_mul]
  let U:=∑i,w i*A i u
  let Vv:=∑i,w i*A i v
  let Z:=∑i,w i*(A i u*A i v)
  have d:mean A ε x u=U:=by simp [mean,U,w,_root_.sum_apply]
  simp only [d]
  calc _=(Z-U*Vv)/ε:=by
          dsimp [Z,Vv];rw [Finset.mul_sum,←Finset.sum_sub_distrib,Finset.sum_div]
          apply Finset.sum_congr rfl;intro i _;dsimp [w];ring
       _=(∑i,∑j,w i*w j*((A i u-A j u)*(A i v-A j v)))/(2*ε):=by rw [cov];dsimp [U,Vv,Z];ring
       _=_:=by
         simp only [Finset.sum_div];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
         dsimp [pairWeight,w];ring

theorem hessian_psd (A:I→V→L[ℝ]ℝ) {ε:ℝ} (ep:0<ε) (x v:V):
    0≤fderiv ℝ (fun y=>fderiv ℝ (potential A ε) y v) x v:=by
  rw [hessian_pairs A ep];exact Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>mul_nonneg (pairWeight_nonneg _ ep ..) (mul_self_nonneg _)

theorem weight_tail (A:I→V→L[ℝ]ℝ) {ε:ℝ} (ep:0<ε) (x:V) (i m:I):
    weights A ε x i≤Real.exp ((A i x-A m x)/ε):=by
  rw [sub_div,Real.exp_sub]
  apply div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
  exact Finset.single_le_sum (f:=terms A ε x) (fun j _=>(Real.exp_pos _).le) (Finset.mem_univ m)

theorem pair_tail (A:I→V→L[ℝ]ℝ) {ε:ℝ} (ep:0<ε) (x:V) (i j m:I) (δ:ℝ) (gap:A i x+δ≤A m x):
    pairWeight A ε x i j≤Real.exp (-δ/ε)/(2*ε):=by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_of_le_one_right (weights_pos ..).le (weights_le_one A ε x j)).trans
    ((weight_tail A ep x i m).trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) ep.le)))
end EAC.ResultI.Weighted15.Fan
end
