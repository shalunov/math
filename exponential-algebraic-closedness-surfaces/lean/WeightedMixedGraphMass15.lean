module
public import WeightedSoftConcentration15
public import WeightedFanPairJacobian15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Fan
open StrictCone (axis)
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def chartMixed (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (a b:ℝ) (g:Vec 2→Vec n) (v:Vec 2):ℝ≥0∞:=
  ENNReal.ofReal (mixedLevi (potential (imaginary A) a) (potential (imaginary B) b) (g v) (fderiv ℂ g v (axis 0)) (fderiv ℂ g v (axis 1))).re

abbrev Pairs (I J:Type*) := (I×I)×(J×J)
def pairProjection (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (s:Pairs I J):Fin 2→MvPolynomial (Fin n) ℂ:=
  edgePolys A B s.1.1 s.1.2 s.2.1 s.2.2
def expTerm (p:Fin 2→MvPolynomial (Fin n) ℂ) (a b:ℝ) (g:Vec 2→Vec n) (v:Vec 2):ℝ≥0∞:=
  bankJac p g v^2*ENNReal.ofReal (envelope Finset.univ ![a,b] (projected p g v))

theorem chartMixed_bound (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) {a b:ℝ} (ap:0<a) (bp:0<b) (g:Vec 2→Vec n) (v:Vec 2) (ag:AnalyticAt ℂ g v):
    chartMixed A B a b g v≤∑t:Pairs I J,expTerm (pairProjection A B t) a b g v:=by
  let u:=fderiv ℂ g v (axis 0)
  let w:=fderiv ℂ g v (axis 1)
  let T:=fun t:Pairs I J=>pairWeight (imaginary A) a (g v) t.1.1 t.1.2*pairWeight (imaginary B) b (g v) t.2.1 t.2.2*‖edgeMinor A B t.1.1 t.1.2 t.2.1 t.2.2 u w‖^2
  have h:(∑t:Pairs I J,T t)=(mixedLevi (potential (imaginary A) a) (potential (imaginary B) b) (g v) u w).re:=by
    rw [mixed_positive_sum A B ap bp,Complex.ofReal_re];simp only [T,Fintype.sum_prod_type]
  change ENNReal.ofReal (mixedLevi _ _ _ u w).re≤_
  rw [←h,ENNReal.ofReal_sum_of_nonneg (fun t _=>mul_nonneg (mul_nonneg (pairWeight_nonneg _ ap ..) (pairWeight_nonneg _ bp ..)) (sq_nonneg _))]
  exact Finset.sum_le_sum (fun t _=>fan_pair_dominate A B t.1.1 t.1.2 t.2.1 t.2.2 ap bp g v ag)

theorem expTerm_meas {S:Set (Vec n)} {π:Vec n→Vec 2} (B:TraceBank S π) (K:Set (Vec n)) (mk:MeasurableSet K)
    (k:B.Index) (p:Fin 2→MvPolynomial (Fin n) ℂ) (a b:ℝ):AEMeasurable (expTerm p a b (B.g k.1 k.2)) (volume.restrict (B.piece K k)):=by
  let s:=B.piece K k
  have sp:s⊆B.Ω k.1:=inter_subset_left.trans (B.sub k.1)
  have sm:ContDiffOn ℂ 1 (projected p (B.g k.1 k.2)) (B.Ω k.1):=contDiffOn_pi.mpr fun j=>holomorphic_projection_smooth (B.graphs.1 k) (p j)
  have me:AEMeasurable (projected p (B.g k.1 k.2)) (volume.restrict s):=(sm.continuousOn.mono sp).aemeasurable (B.piece_meas mk k)
  have m:Measurable (envelope Finset.univ ![a,b]):=by
    unfold envelope;apply Finset.measurable_fun_prod;intro i _
    exact (laplace_meas _).comp (Complex.continuous_im.measurable.comp (measurable_pi_apply _))
  exact ((detDensity_ae (B.opn k.1) (B.piece_meas mk k) sp sm).pow_const 2).mul ((ENNReal.measurable_ofReal.comp m).comp_aemeasurable me)

theorem chartMixed_mass_le (S:Set (Vec n)) (π:Vec n→Vec 2) (B:TraceBank S π) (K:Set (Vec n)) (mk:MeasurableSet K)
    (A:I→Vec n→L[ℂ]ℂ) (C:J→Vec n→L[ℂ]ℂ) {a b:ℝ} (ap:0<a) (bp:0<b):
    (∑'k:B.Index,∫⁻v in B.piece K k,chartMixed A C a b (B.g k.1 k.2) v)≤
      ∑t:Pairs I J,∑'k:B.Index,∫⁻v in B.piece K k,expTerm (pairProjection A C t) a b (B.g k.1 k.2) v:=by
  rw [←Summable.tsum_finsetSum (fun _ _=>ENNReal.summable)]
  apply ENNReal.tsum_le_tsum;intro k
  rw [←lintegral_finsetSum' _ (fun t _=>expTerm_meas B K mk k (pairProjection A C t) a b)]
  apply setLIntegral_mono' (B.piece_meas mk k);intro v hv
  exact chartMixed_bound A C ap bp _ v ((B.charts k.1 v (B.sub k.1 hv.1)).1 k.2)

theorem mixed_mass_finite (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (A:I→Vec n→L[ℂ]ℂ) (C:J→Vec n→L[ℂ]ℂ) (K:Set (Vec n)) (compact:IsCompact K):
    ∃M:ℝ≥0∞,M≠⊤ ∧ ∀(π:Vec n→Vec 2) (B:TraceBank S π) (a b:ℝ),0<a→0<b→
      (∑'k:B.Index,∫⁻v in B.piece K k,chartMixed A C a b (B.g k.1 k.2) v)≤M:=by
  choose M mf bound using fun t:Pairs I J=>projected_exp_mass S pr up (pairProjection A C t) K compact Finset.univ
  refine ⟨∑t,M t,ENNReal.sum_ne_top.mpr (fun t _=>mf t),fun π B a b ap bp=>?_⟩
  refine (chartMixed_mass_le S π B K compact.isClosed.measurableSet A C ap bp).trans (Finset.sum_le_sum (fun t _=>?_))
  exact bound t π B ![a,b] (fun i=>by fin_cases i <;>assumption)

theorem mixed_cut_zero (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id 3) (π:Vec n→Vec 2) (B:TraceBank S π)
    (A:I→Vec n→L[ℂ]ℂ) (C:J→Vec n→L[ℂ]ℂ) (K:Set (Vec n)) (compact:IsCompact K)
    (f:MvPolynomial (Fin n) ℂ) (nf:∃x∈S,eval x f≠0) (ε δ:ℕ→ℝ) (ep:∀m,0<ε m) (el:Tendsto ε atTop (𝓝 0)) (dl:Tendsto δ atTop (𝓝 0)):
    let Z:=fun m=>K∩{x|‖eval x f‖≤δ m}
    Tendsto (fun m=>∑'k:B.Index,∫⁻v in B.piece (Z m) k,chartMixed A C (ε m) (ε m) (B.g k.1 k.2) v) atTop (𝓝 0):=by
  intro Z
  have con (t:Pairs I J):Tendsto (fun m=>∑'k:B.Index,∫⁻v in B.piece (Z m) k,expTerm (pairProjection A C t) (ε m) (ε m) (B.g k.1 k.2) v) atTop (𝓝 0):=by
    have eq (m):(![ε m,ε m]:Fin 2→ℝ)=fun _=>ε m:=by funext i;fin_cases i <;>rfl
    simpa only [expTerm,eq] using projected_exp_cut S pr up π B (pairProjection A C t) K compact Finset.univ f nf ε δ ep el dl
  have lim:=tendsto_finsetSum Finset.univ (fun t _=>con t)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _ : ℕ=>(0:ℝ≥0∞)) tendsto_const_nhds (by simpa using lim) (fun _=>bot_le)
  exact fun m=>chartMixed_mass_le S π B (Z m) (compact.isClosed.measurableSet.inter ((isClosed_le f.continuous_eval.norm continuous_const).measurableSet)) A C (ep m) (ep m)
end EAC.ResultI.Weighted15.Fan
end
