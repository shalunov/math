module
public import SKColdCurrentLebowitz
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace SKCold.Current

variable {E V : Type} [Fintype E] [Fintype V]

def retardedInterp (L J : E → ℝ) (t : ℝ) : E → ℝ := fun e => L e+t*J e

omit [Fintype V] in
theorem retardedInterp_action (src dst : E → V) (L J : E → ℝ) (t : ℝ)
    (σ : V → Parity) :
    bondAction src dst (retardedInterp L J t) σ =
      bondAction src dst L σ+t*bondAction src dst J σ := by
  unfold bondAction retardedInterp
  simp only [add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

private theorem character_pair (σ : V → Parity) (u v : V) :
    spinDot σ (endpointParity u v)=σ u+σ v := by
  rw [endpointParity,spinDot_add_right,spinDot_site,spinDot_site]

theorem retarded_partition_hasDerivAt (src dst : E → V) (L J : E → ℝ)
    (A : V → Parity) (t : ℝ) :
    HasDerivAt (fun x : ℝ => spinPartition (bondAction src dst (retardedInterp L J x)) A)
      (∑ e : E,J e*spinPartition (bondAction src dst (retardedInterp L J t))
        (A+endpointParity (src e) (dst e))) t := by
  let H := bondAction src dst L
  let W := bondAction src dst J
  let B := bondAction src dst (retardedInterp L J t)
  have h (σ : V → Parity) :
      HasDerivAt (fun x : ℝ => Real.exp (bondAction src dst (retardedInterp L J x) σ) *
        spinChar (spinDot σ A))
        (Real.exp (B σ)*W σ*spinChar (spinDot σ A)) t := by
    simp only [retardedInterp_action,B,W]
    have h0 : HasDerivAt (fun x : ℝ => H σ+x*W σ) (W σ) t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (W σ)).const_add (H σ)
    exact h0.exp.mul_const _
  have hh := HasDerivAt.fun_sum (u := (univ : Finset (V → Parity))) (fun σ _ => h σ)
  have hs : (∑ σ : V → Parity, Real.exp (B σ)*W σ*spinChar (spinDot σ A)) =
      ∑ e : E,J e*spinPartition B (A+endpointParity (src e) (dst e)) := by
    simp only [W,bondAction,spinPartition,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro σ _
    simp only [spinDot_add_right,character_pair,spinChar_add]
    ring
  rw [hs] at hh
  exact hh

/-- The literal normalized finite-temperature Gibbs derivative of each
two-point function under retarded bond interpolation. -/
theorem retarded_expect_hasDerivAt (src dst : E → V) (L J : E → ℝ)
    (A : V → Parity) (t : ℝ) :
    HasDerivAt (fun x : ℝ => spinExpect (bondAction src dst (retardedInterp L J x)) A)
      (∑ e : E, J e * (spinExpect (bondAction src dst (retardedInterp L J t))
        (A+endpointParity (src e) (dst e)) -
        spinExpect (bondAction src dst (retardedInterp L J t)) A *
        spinExpect (bondAction src dst (retardedInterp L J t)) (endpointParity (src e) (dst e)))) t := by
  let B := bondAction src dst (retardedInterp L J t)
  let Z := spinPartition B 0
  have hZ : Z≠0 := (spinPartition_empty_pos B).ne'
  have h1 := retarded_partition_hasDerivAt src dst L J A t
  have h0 := retarded_partition_hasDerivAt src dst L J 0 t
  refine HasDerivAt.congr_deriv (h1.fun_div h0 hZ) ?_
  simp only [spinExpect,zero_add,Finset.mul_sum,Finset.sum_mul,
    ←Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  field_simp

/-- Exact ordered two-orientation source inequality for differentiating
the finite zero-field two-point function. It is valid at every nonnegative
retarded interpolation point; no biased comparison is asserted. -/
theorem retarded_deriv_twoPoint_le (src dst : E → V) {L J : E → ℝ}
    (hL : ∀ e,0≤L e) (hJ : ∀ e,0≤J e) {t : ℝ} (ht : 0≤t) (a b : V) :
    deriv (fun x : ℝ => spinExpect (bondAction src dst (retardedInterp L J x))
      (endpointParity a b)) t ≤
      ∑ e : E,J e *
        (spinExpect (bondAction src dst (retardedInterp L J t)) (endpointParity b (dst e)) *
          spinExpect (bondAction src dst (retardedInterp L J t)) (endpointParity (src e) a) +
        spinExpect (bondAction src dst (retardedInterp L J t)) (endpointParity a (dst e)) *
          spinExpect (bondAction src dst (retardedInterp L J t)) (endpointParity (src e) b)) := by
  rw [(retarded_expect_hasDerivAt src dst L J (endpointParity a b) t).deriv]
  apply Finset.sum_le_sum
  intro e _
  refine mul_le_mul_of_nonneg_left ?_ (hJ e)
  have hp (e : E) : 0≤retardedInterp L J t e :=
    add_nonneg (hL e) (mul_nonneg ht (hJ e))
  have hFour := originalSpin_Lebowitz src dst hp a b (src e) (dst e)
  linarith only [hFour]

end SKCold.Current
end

#print axioms SKCold.Current.retarded_partition_hasDerivAt
#print axioms SKCold.Current.retarded_expect_hasDerivAt

#print axioms SKCold.Current.retarded_deriv_twoPoint_le
