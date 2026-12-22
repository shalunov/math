module
public import WeightedCycleCoefficient15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {r n:ℕ}
abbrev dz (j:Fin n) (f:Vec n→ℂ) (x:Vec n):ℂ:=partialDz (fderiv ℝ f x) j
def db (j:Fin n) (f:Vec n→ℂ) (x:Vec n):ℂ:=conj (dz j (fun y=>conj (f y)) x)
theorem dz_eq (j:Fin n) (f:Vec n→ℂ) (x:Vec n):dz j f x=StrictCone.dZ f x (StrictCone.axis j):=by
  unfold dz partialDz scalarDz StrictCone.dZ StrictCone.axis
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.single_apply]
  have eq:Pi.single j Complex.I=(Complex.I • Pi.single j 1:Vec n):=by ext k;by_cases h:k=j <;>simp [h,Pi.single_apply]
  rw [eq]

theorem continuous_dz (j:Fin n) (f:Vec n→ℂ) (sm:ContDiff ℝ 1 f):Continuous (dz j f):=by
  simp only [funext (dz_eq j f),StrictCone.dZ]
  exact (((sm.continuous_fderiv one_ne_zero).clm_apply continuous_const).sub (((sm.continuous_fderiv one_ne_zero).clm_apply continuous_const).const_mul _)).div_const _
theorem compact_dz (j:Fin n) (f:Vec n→ℂ) (hs:HasCompactSupport f):HasCompactSupport (dz j f):=by
  apply HasCompactSupport.of_support_subset_isCompact hs
  intro x h;by_contra mem
  exact h (by simp [dz,fderiv_of_notMem_tsupport ℝ mem,partialDz,scalarDz])

def CycleClosed (S:Set (Vec n)) (π:Vec n→Vec (r+1)):Prop:=
  ∀(f:Vec n→ℂ),ContDiff ℝ 1 f→HasCompactSupport f→
    ∀(a:Fin r→MvPolynomial (Fin n) ℂ) (b:Fin (r+1)→MvPolynomial (Fin n) ℂ),
      (∑j,cycleCoeff S π (Fin.cons (X j) a) b (dz j f))=0

theorem cycleClosed_bar {S:Set (Vec n)} {π:Vec n→Vec (r+1)} (c:CycleClosed S π)
    (f:Vec n→ℂ) (sm:ContDiff ℝ 1 f) (hs:HasCompactSupport f)
    (a:Fin r→MvPolynomial (Fin n) ℂ) (b:Fin (r+1)→MvPolynomial (Fin n) ℂ):
    (∑j,cycleCoeff S π b (Fin.cons (X j) a) (db j f))=0:=by
  have z:=c (fun y=>conj (f y)) (Complex.conjCLE.toContinuousLinearMap.contDiff.comp sm) (hs.comp_left (map_zero _)) a b
  apply_fun conj at z
  change (∑j,cycleCoeff S π b (Fin.cons (X j) a) (fun y=>conj (dz j (fun y=>conj (f y)) y)))=0
  simpa only [map_sum,map_zero,cycleCoeff_conj] using z

theorem cycleClosed_of_stokes (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id ((r+1)+1)) (π:Vec n→Vec (r+1))
    (st:∀(f:Vec n→ℂ),ContDiff ℝ 1 f→HasCompactSupport f→∀p q,(∫u,frameTrace S π (graphBdry f p q) u)=0):CycleClosed S π:=by
  intro f sm hs a b
  have i (j:Fin n):Integrable (frameTrace S π (coeffForm (dz j f) (Fin.cons (X j) a) b)) volume:=
    coeffForm_integrable S pr up π _ _ _ (continuous_dz _ _ sm) (compact_dz _ _ hs)
  rw [show (∑j,cycleCoeff S π (Fin.cons (X j) a) b (dz j f))=∫u,∑j,frameTrace S π (coeffForm (dz j f) (Fin.cons (X j) a) b) u from (integral_finsetSum _ fun j _=>i j).symm,←st f sm hs a b]
  apply integral_congr_ae;apply ae_of_all;intro u;by_cases h:Nonempty (FiberFrame S π u)
  · simp only [frameTrace,dif_pos h];rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j _
    exact (graphBdry_expand f sm a b _ u ((Classical.choice h).good.self_of_nhds.1 j)).symm
  · simp [frameTrace,h]

theorem affine_closed_coefficients (S:Set (Vec n)) (pr:ClosedPrime S) (lo:AtLeast S id (r+1)) (up:¬AtLeast S id ((r+1)+1)):
    ∃(P:Fin (r+1)→MvPolynomial (Fin n) ℂ) (D:MvPolynomial (Fin (r+1)) ℂ),D≠0 ∧
      let π:=fun (x:Vec n) i=>eval x (P i)
      (∃x∈S,eval (π x) D≠0) ∧ (∀u,eval u D≠0→Nonempty (FiberFrame S π u)) ∧ CycleClosed S π:=by
  obtain ⟨P,D,nd,ng,atl,s⟩:=affine_mixed_stokes S pr lo up
  exact ⟨P,D,nd,ng,atl,cycleClosed_of_stokes S pr up _ (fun f sm hs p q=>(s f sm hs p q).2)⟩
end EAC.ResultI.Weighted15
end
