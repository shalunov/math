module
public import SKColdOpenMeshFreePair
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Passive Transfer Marked
open scoped Classical BigOperators
namespace SKCold
open Current

private theorem step_mul_sg_sum (r : ℝ) (a : Bool) :
    (∑ b : Bool,step r a b*(sg a*sg b))=r := by
  cases a <;> norm_num [Fintype.sum_bool,step,sg] <;> ring

private theorem step_bool_sum (r : ℝ) (a : Bool) : (∑ b : Bool,step r a b)=1 := by
  cases a <;> norm_num [Fintype.sum_bool,step,sg] <;> ring

private theorem bool_four_mark (r₁ r₂ r₃ : ℝ) :
    (1/2:ℝ)*(∑ a : Bool,∑ b : Bool,∑ c : Bool,∑ d : Bool,
      (step r₁ a b*step r₂ b c*step r₃ c d)*((sg a*sg b)*(sg c*sg d)))=r₁*r₃ := by
  have hh (a b c : Bool) :
      (∑ d : Bool,(step r₁ a b*step r₂ b c*step r₃ c d)*((sg a*sg b)*(sg c*sg d)))=
        step r₁ a b*(sg a*sg b)*step r₂ b c*r₃ := by
    conv_rhs => rw [←step_mul_sg_sum r₃ c,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  simp_rw [hh]
  have h₂ (a b : Bool) :
      (∑ c : Bool,step r₁ a b*(sg a*sg b)*step r₂ b c*r₃)=
        step r₁ a b*(sg a*sg b)*r₃ := by
    rw [←Finset.sum_mul,←Finset.mul_sum,step_bool_sum,mul_one]
  simp_rw [h₂,←Finset.sum_mul,step_mul_sg_sum,Fintype.sum_bool]
  ring

private theorem sum_arrow_bool {n : ℕ} (F : (Fin (n+1)→Bool)→ℝ) :
    (∑ a,F a)=∑ b : Bool,∑ u : Fin n→Bool,F (Fin.cons b u) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1)=>Bool)
  calc
    _ = ∑ t : Bool×(Fin n→Bool),F (e t) :=
      (Fintype.sum_equiv e (fun t=>F (e t)) F (fun _=>rfl)).symm
    _ = _ := Fintype.sum_prod_type _

/-- The exact fair-telegraph four-pin moment. The intermediate interval
does not enter when the pins are paired in chronological order. -/
theorem freePrior_four_ordered {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ a b c d : ℝ} (prior : RateP Γ μ) (hab : a<b) (hbc : b<c) (hcd : c<d) :
    (∫ y,(signP y a*signP y b)*(signP y c*signP y d) ∂μ)=rho Γ (b-a)*rho Γ (d-c) := by
  let x : SiteX 3→ℝ := ![a,b,c,d]
  let F : Spins 3→ℝ := fun v=>(spin v 0*spin v 1)*(spin v 2*spin v 3)
  have hx : StrictMono x := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    fin_cases j
    · exact hab
    · exact hbc
    · exact hcd
  change (∫ y,F (sampleP x y) ∂μ)=_
  rw [expandSample,integral_finsetSum _ (fun z _=>(integrable_const _).indicator (cylinderMeas x z))]
  simp_rw [integral_indicator_const _ (cylinderMeas _ _),smul_eq_mul,priorRestriction prior x hx]
  simp_rw [mul_assoc]
  rw [←Finset.mul_sum]
  have hprod (u : Spins 3) : piecesP Γ x u =
      step (rho Γ (b-a)) (u 0) (u 1)*step (rho Γ (c-b)) (u 1) (u 2)*
        step (rho Γ (d-c)) (u 2) (u 3) := by
    unfold piecesP
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
    change step (rho Γ (b-a)) (u 0) (u 1)*(step (rho Γ (c-b)) (u 1) (u 2)*
      step (rho Γ (d-c)) (u 2) (u 3))=_
    ring
  simp_rw [hprod]
  rw [sum_arrow_bool]
  simp_rw [sum_arrow_bool]
  have hzero (f : (Fin 0→Bool)→ℝ) : (∑ s,f s)=f (Fin.elim0) := by
    rw [Fintype.sum_unique]
    congr 1
  simp_rw [hzero]
  exact bool_four_mark (rho Γ (b-a)) (rho Γ (c-b)) (rho Γ (d-c))

private theorem sign_sq (y : PathP) (t : ℝ) : signP y t*signP y t=1 := by
  unfold signP
  cases bitP y t <;> norm_num [sg]

private theorem rho_zero' (Γ : ℝ) : rho Γ 0=1 := by simp [rho]

private theorem rho_add' (Γ s t : ℝ) : rho Γ (s+t)=rho Γ s*rho Γ t := by
  unfold rho
  rw [mul_add,Real.exp_add]

/-- Same exact four-pin moment at all weakly ordered times, including
coincident pins. No assumption on one-sided pointwise sample limits. -/
theorem freePrior_four_weakly_ordered {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ a b c d : ℝ} (prior : RateP Γ μ) (hab : a≤b) (hbc : b≤c) (hcd : c≤d) :
    (∫ y,(signP y a*signP y b)*(signP y c*signP y d) ∂μ)=rho Γ (b-a)*rho Γ (d-c) := by
  rcases hab.lt_or_eq with hab|rfl
  · rcases hcd.lt_or_eq with hcd|rfl
    · rcases hbc.lt_or_eq with hbc|rfl
      · exact freePrior_four_ordered prior hab hbc hcd
      · simp_rw [show ∀ y : PathP,(signP y a*signP y b)*(signP y b*signP y d)=
          signP y a*signP y d from fun y=>by
            rw [mul_assoc,←mul_assoc (signP y b),sign_sq,one_mul]]
        rw [freePriorPair_abs prior,abs_of_nonneg (sub_nonneg.mpr (hab.le.trans hcd.le)),
          ←rho_add',show b-a+(d-b)=d-a by ring]
    · simp_rw [sign_sq,mul_one,sub_self,rho_zero']
      simp only [freePriorPair_abs prior,abs_of_nonneg (sub_nonneg.mpr hab.le),mul_one]
  · simp_rw [sign_sq,one_mul,sub_self,rho_zero']
    simp only [freePriorPair_abs prior,abs_of_nonneg (sub_nonneg.mpr hcd),one_mul]

end SKCold
end
#print axioms SKCold.freePrior_four_ordered
#print axioms SKCold.freePrior_four_weakly_ordered
