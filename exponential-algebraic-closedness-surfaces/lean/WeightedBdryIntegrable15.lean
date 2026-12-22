module
public import WeightedTraceMeasure15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {e n r:ℕ}

theorem trace_enorm_sum {I:Type*} [Fintype I] (S:Set (Vec n)) (π:Vec n→Vec e) (L:(Vec e→Vec n)→Vec e→ℂ)
    (N:I→(Vec e→Vec n)→Vec e→ℝ≥0∞) (c:ℝ≥0∞) (bd:∀g v,AnalyticAt ℂ g v→‖L g v‖ₑ≤∑j,c*N j g v) (u:Vec e):
    ‖frameTrace S π L u‖ₑ≤∑j,c*frameTrace S π (N j) u:=by
  by_cases h:Nonempty (FiberFrame S π u)
  · let F:=Classical.choice h
    simp only [frameTrace,dif_pos h,Finset.mul_sum]
    refine (enorm_sum_le ..).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun i _=>bd _ _ (F.good.self_of_nhds.1 i))
  · simp [frameTrace,h]

theorem bdry_integrable (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id ((r+1)+1)) (π:Vec n→Vec (r+1))
    (ψ:Vec n→ℂ) (sm:ContDiff ℝ 1 ψ) (hs:HasCompactSupport ψ)
    (p:Fin r→MvPolynomial (Fin n) ℂ) (q:Fin (r+1)→MvPolynomial (Fin n) ℂ):
    Integrable (frameTrace S π (graphBdry ψ p q)) volume:=by
  obtain ⟨C,cn,db⟩:=partial_bound ψ sm hs
  let a:=ENNReal.ofReal C
  let K:=tsupport ψ
  let P:Fin n→Fin (r+1)→MvPolynomial (Fin n) ℂ:=fun j=>Fin.cons (X j) p
  let N:=fun j=>mask K (fun g v=>bankJac (P j) g v*bankJac q g v)
  have bound (g:Vec (r+1)→Vec n) (v:Vec (r+1)) (ag:AnalyticAt ℂ g v):‖graphBdry ψ p q g v‖ₑ≤∑j,a*N j g v:=by
    rw [graphBdry_expand ψ sm p q g v ag]
    apply (enorm_sum_le ..).trans;apply Finset.sum_le_sum;intro j _
    by_cases mem:g v∈K
    · change ‖_‖ₑ≤a*(if g v∈K then bankJac (P j) g v*bankJac q g v else 0)
      rw [if_pos mem]
      change ‖_‖ₑ≤ENNReal.ofReal C*(ENNReal.ofReal ‖(fderiv ℂ (projected (P j) g) v).det‖*ENNReal.ofReal ‖(fderiv ℂ (projected q g) v).det‖)
      simp only [←ofReal_norm,norm_mul,Complex.norm_conj]
      rw [←ENNReal.ofReal_mul (norm_nonneg _),←ENNReal.ofReal_mul cn]
      apply ENNReal.ofReal_le_ofReal;rw [←mul_assoc];gcongr;exact db j _
    · rw [fderiv_of_notMem_tsupport ℝ mem];simp [partialDz,scalarDz,N,mask,mem]
  refine ⟨(bdry_meas S π ψ sm p q).aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr ?_⟩
  have meas j:AEMeasurable (frameTrace S π (N j)) volume:=pair_meas S π K hs.isClosed.measurableSet (P j) q
  have finite j:(∫⁻u,frameTrace S π (N j) u)≠⊤:=trace_pair_finite S pr up π K hs (P j) q
  calc _≤∫⁻u,∑j,a*frameTrace S π (N j) u:=lintegral_mono (trace_enorm_sum S π _ N a bound)
       _=∑j,a*(∫⁻u,frameTrace S π (N j) u):=by
          have am (j:Fin n):AEMeasurable (fun u=>a*frameTrace S π (N j) u) volume:=aemeasurable_const.mul (meas j)
          rw [lintegral_finsetSum' Finset.univ (fun j _=>am j)]
          simp only [lintegral_const_mul' a _ (show a≠⊤ from ENNReal.ofReal_ne_top)]
       _<⊤:=by exact (ENNReal.sum_ne_top.mpr fun j _=>ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finite j)).lt_top
end EAC.ResultI.Weighted15
end
