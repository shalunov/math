module
public import WeightedGraphTest15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
open StrictCone (axis)
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem surface_bank (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (i j:I) (k l:J):
    mixedBank A B emptyRows i j k l=edgePolys A B i j k l:=by funext v;fin_cases v <;>rfl

theorem surface_density (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) {ε δ:ℝ} (ep:0<ε) (dp:0<δ)
    (f:Vec n→ℂ) (g:Vec 2→Vec n) (u:Vec 2) (ag:AnalyticAt ℂ g u):
    (16:ℂ)*(∑c,∑d,∑a,∑b,coeffForm (fun y=>f y*mixedWeight A B ε δ y a b c d)
       (mixedBank A B emptyRows a b c d) (mixedBank A B emptyRows a b c d) g u)=
    f (g u)*((chartMixed A B ε δ g u).toReal:ℂ):=by
  let x:=g u
  let a:=fderiv ℂ g u (axis 0)
  let b:=fderiv ℂ g u (axis 1)
  have non:=mixed_nonneg A B ep dp x a b
  rw [chartMixed,ENNReal.toReal_ofReal non,mixed_positive_sum A B ep dp,Complex.ofReal_re]
  simp only [surface_bank,Finset.mul_sum,Complex.ofReal_sum,coeffForm,mixedWeight,polyDet,minor_jac _ _ _ _ _ _ _ _ ag.differentiableAt]
  rw [swap_blocks]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro k _;apply Finset.sum_congr rfl;intro l _
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,←Complex.mul_conj'];ring

theorem surface_trace (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id 3) (π:Vec n→Vec 2)
    (f:Vec n→ℂ) (fc:Continuous f) (fh:HasCompactSupport f) (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) {ε δ:ℝ} (ep:0<ε) (dp:0<δ):
    (16:ℂ)*leviAction S π emptyRows emptyRows f (wall A ε) (wall B δ)=
      ∫u,frameTrace S π (fun g v=>f (g v)*((chartMixed A B ε δ g v).toReal:ℂ)) u:=by
  let P:=fun (s:J×J×I×I)=>mixedBank A B emptyRows s.2.2.1 s.2.2.2 s.1 s.2.1
  let w:=fun (s:J×J×I×I) y=>f y*mixedWeight A B ε δ y s.2.2.1 s.2.2.2 s.1 s.2.1
  have i (s):Integrable (frameTrace S π (coeffForm (w s) (P s) (P s))) volume:=
    coeffForm_integrable S pr up π _ _ _ (fc.mul (((pairWeight_smooth A ε s.2.2.1 s.2.2.2).continuous.mul (pairWeight_smooth B δ s.1 s.2.1).continuous).div_const _)) fh.mul_right
  rw [mixed_action S pr up π _ _ f fc fh A B ep dp]
  change _* (∑c,∑d,∑a,∑b,cycleCoeff S π (P (c,d,a,b)) (P (c,d,a,b)) (w (c,d,a,b)))=_
  rw [←show (∑s:J×J×I×I,cycleCoeff S π (P s) (P s) (w s))=(∑c,∑d,∑a,∑b,cycleCoeff S π (P (c,d,a,b)) (P (c,d,a,b)) (w (c,d,a,b))) from by simp only [Fintype.sum_prod_type]]
  simp only [cycleCoeff];rw [←integral_finsetSum _ (fun s _=>i s),←integral_const_mul]
  apply integral_congr_ae;apply ae_of_all;intro u;by_cases h:Nonempty (FiberFrame S π u)
  · simp only [frameTrace,dif_pos h];rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _
    simpa only [Fintype.sum_prod_type] using surface_density A B ep dp f _ u ((Classical.choice h).good.self_of_nhds.1 j)
  · simp [frameTrace,h]
end EAC.ResultI.Weighted15.Fan
end
