module
public import SKColdOpenMeshMatrixDerivative
public import SKColdCurrentOpenMeshCompare
public import DLRMoving
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
noncomputable section
open MeasureTheory Passive Transfer Marked Set Finset
open scoped Classical BigOperators
namespace SKCold.Current

private theorem freePriorPair_increasing {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) {s t : ℝ} (hst : s<t) :
    (∫ y, signP y s*signP y t ∂μ)=rho Γ (t-s) := by
  let x : SiteX 1 → ℝ := ![s,t]
  have hx : regular (t-s) x := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [x] <;> ring
  have hh := priorTest prior (sub_pos.mpr hst) hx (fun a => spin a 0*spin a 1)
  have hl (y : PathP) : spin (sampleP x y) 0*spin (sampleP x y) 1=signP y s*signP y t := rfl
  simp_rw [hl] at hh
  rw [hh]
  let e : Spins 1 ≃ Bool×Bool := finTwoArrowEquiv Bool
  have hR : (∑ a : Spins 1,freeP (rho Γ (t-s)) a*(spin a 0*spin a 1)) =
      ∑ p : Bool×Bool,step (rho Γ (t-s)) p.1 p.2*(sg p.1*sg p.2) := by
    apply Fintype.sum_equiv e
    intro a
    simp only [freeP,Fin.prod_univ_one,spin,show e a=(a 0,a 1) from rfl]
    rfl
  rw [hR,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,step,sg]
  norm_num
  ring

theorem freePriorPair_abs {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (s t : ℝ) :
    (∫ y, signP y s*signP y t ∂μ) = rho Γ |t-s| := by
  rcases lt_trichotomy s t with h|rfl|h
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact freePriorPair_increasing prior h
  · have heq (y : PathP) : signP y s*signP y s=1 := by
      unfold signP
      cases bitP y s <;> norm_num [sg]
    simp only [heq,integral_const,sub_self,abs_zero,rho,mul_zero,Real.exp_zero]
    simp
  · have hab : |t-s|=s-t := by rw [abs_of_neg (sub_neg.mpr h),neg_sub]
    rw [hab]
    calc
      _ = ∫ y,signP y t*signP y s ∂μ := integral_congr_ae
        (Filter.Eventually.of_forall fun y => mul_comm _ _)
      _ = _ := freePriorPair_increasing prior h

/-- At t=0 the actual original open mesh response is the line telegraph
correlation, independent of the endpoints of the ambient open interval.
The prior is the physical stationary rate-Γ Markov law already used for
the arbitrary finite window, not a selected stable phase assumption. -/
theorem openPhysicalPair_zero {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ h : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hh : 0<h)
    {n : ℕ} (K : ℝ → ℝ) {x : Fin (n+1) → ℝ} (hx : regular h x)
    (a b : Fin (n+1)) :
    openPhysicalPair Γ h K x 0 a b=rho Γ |x b-x a| := by
  let W := fun p : Spins n => freeP (rho Γ h) p
  have hwt (p : Spins n) :
      Transfer.weight Γ h 0 (fun _ => 0) x p=W p := by
    rw [openForm]
    simp [W,actP]
  have hnorm : (1/2:ℝ)*∑ p : Spins n,W p=1 := by
    simpa only [W,mul_one,integral_const,probReal_univ,smul_eq_mul,one_mul]
      using (priorTest prior hh hx (fun _ => (1:ℝ))).symm
  have hpair := priorTest prior hh hx (fun p => spin p a*spin p b)
  change (∫ y,signP y (x a)*signP y (x b) ∂μ) =
    (1/2:ℝ)*∑ p : Spins n,W p*(spin p a*spin p b) at hpair
  have hQ : openPhysicalPair Γ h K x 0 a b=originalMeshPair Γ h (fun _ => 0) x a b := by
    have heq : openPhysicalFamily Γ h K x 0=openMeshJ Γ h (fun _ => 0) x := by
      funext e
      simp only [openPhysicalFamily,retardedInterp,zero_mul,add_zero]
    rw [originalMeshPair_eq hΓ hh,openPhysicalPair,heq]
  rw [hQ,←freePriorPair_abs prior (x a) (x b),hpair]
  unfold originalMeshPair Transfer.gibbs
  have hnorm' : (∑ p : Spins n,W p)=2 := by linarith
  simp only [hwt,hnorm',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

end SKCold.Current
end
#print axioms SKCold.Current.freePriorPair_abs
#print axioms SKCold.Current.openPhysicalPair_zero
