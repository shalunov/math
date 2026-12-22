module
public import WeightedWallCoefficient15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
variable {n r:ℕ}

def singleJac (p:Fin (r+1)→MvPolynomial (Fin n) ℂ) (ε:ℝ) (g:Vec (r+1)→Vec n) (u:Vec (r+1)):ℝ≥0∞:=
  bankJac p g u^2*ENNReal.ofReal (laplace ε (eval (g u) (p 0)).im)

theorem singleJac_meas {S:Set (Vec n)} {π:Vec n→Vec (r+1)} (B:TraceBank S π) (p:Fin (r+1)→MvPolynomial (Fin n) ℂ)
    (ε:ℝ) (i:ℕ) (j:B.J i):AEMeasurable (singleJac p ε (B.g i j)) (volume.restrict (B.part i)):=by
  let a:B.Index:=⟨i,j⟩
  have ge:=B.graphs.1 a
  have jj:=detDensity_ae (B.opn i) (B.measurable i) (B.sub i) (contDiffOn_pi.mpr (fun k=>holomorphic_projection_smooth ge (p k)))
  have v:AEMeasurable (fun u=>eval (B.g i j u) (p 0)) (volume.restrict (B.part i)):=
    ((p 0).continuous_eval.comp_continuousOn (ge.continuousOn.mono (B.sub i))).aemeasurable (B.measurable i)
  exact (jj.pow_const 2).mul ((ENNReal.measurable_ofReal.comp ((laplace_meas ε).comp Complex.continuous_im.measurable)).comp_aemeasurable v)

theorem singleJac_loc (p:Fin (r+1)→MvPolynomial (Fin n) ℂ) (ε:ℝ) (u) (g h:Vec (r+1)→Vec n) (x:g=ᶠ[𝓝 u]h):
    singleJac p ε g u=singleJac p ε h u:=by simp only [singleJac,x.self_of_nhds,bankJac_local p u g h x]

theorem masked_single_meas (S:Set (Vec n)) (π:Vec n→Vec (r+1)) (p:Fin (r+1)→MvPolynomial (Fin n) ℂ) (ε:ℝ)
    (K:Set (Vec n)) (mk:MeasurableSet K):AEMeasurable (frameTrace S π (mask K (singleJac p ε))) volume:=by
  apply frameTrace_meas; · intro u g h eq;simp only [mask,eq.self_of_nhds,singleJac_loc p ε u g h eq]
  intro B i j
  let a:B.Index:=⟨i,j⟩
  apply ((singleJac_meas B p ε i j).indicator (B.piece_meas mk a)).congr
  apply (ae_restrict_iff' (B.measurable i)).mpr (ae_of_all _ ?_);intro x hx
  by_cases hz:B.g i j x∈K <;> simp [TraceBank.piece,mask,a,hx,hz]

/-- One moving Newton normal on an arbitrary-dimensional irreducible graph;
the other e−1 rows may be arbitrary regular functions. -/
theorem singleJac_mass (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id ((r+1)+1))
    (p:Fin (r+1)→MvPolynomial (Fin n) ℂ) (K:Set (Vec n)) (kc:IsCompact K):
    ∃C:ℝ≥0∞,C≠⊤ ∧ ∀(π:Vec n→Vec (r+1)) (ε:ℝ),0<ε→(∫⁻u,frameTrace S π (mask K (singleJac p ε)) u)≤C:=by
  obtain ⟨M,mf,bd⟩:=projected_exp_mass S pr up p K kc {0}
  refine ⟨M,mf,fun π ε ep=>?_⟩
  by_cases hh:(frameBase S π).Nonempty
  · let B:=Classical.choice (partition_frame_base S π hh)
    rw [B.masked_lintegral kc.isClosed.measurableSet _ (singleJac_loc p ε) (singleJac_meas B p ε)]
    simpa only [envelope,Finset.prod_singleton,projected,singleJac] using bd π B (fun _=>ε) (fun _=>ep)
  · have off (u):¬Nonempty (FiberFrame S π u):=fun h=>hh ⟨u,h⟩
    simp [frameTrace,off]

theorem pair_single_mass (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id ((r+1)+1))
    (p q:Fin (r+1)→MvPolynomial (Fin n) ℂ) (same:p 0=q 0) (K:Set (Vec n)) (kc:IsCompact K):
    ∃C:ℝ≥0∞,C≠⊤ ∧ ∀(π:Vec n→Vec (r+1)) (ε:ℝ),0<ε→
      (∫⁻u,frameTrace S π (mask K (fun g v=>bankJac p g v*bankJac q g v*ENNReal.ofReal (laplace ε (eval (g v) (p 0)).im))) u)≤C:=by
  obtain ⟨M,mf,bm⟩:=singleJac_mass S pr up p K kc
  obtain ⟨N,nf,bn⟩:=singleJac_mass S pr up q K kc
  refine ⟨M+N,ENNReal.add_ne_top.mpr ⟨mf,nf⟩,fun π ε ep=>?_⟩
  let P:=mask K (singleJac p ε)
  let Q:=mask K (singleJac q ε)
  refine (lintegral_mono (g:=fun u=>frameTrace S π P u+frameTrace S π Q u) (fun u=>?_)).trans ?_
  · by_cases h:Nonempty (FiberFrame S π u)
    · simp only [frameTrace,dif_pos h,←Finset.sum_add_distrib];apply Finset.sum_le_sum;intro j _
      let g:=(Classical.choice h).g j
      change mask K _ g u≤P g u+Q g u
      by_cases mem:g u∈K
      · simp only [P,Q,mask,if_pos mem,singleJac,←same,←add_mul]
        apply mul_le_mul_of_nonneg_right _ zero_le;by_cases le:bankJac p g u≤bankJac q g u
        · exact (mul_le_mul_of_nonneg_right le (show 0≤bankJac q g u from bot_le)).trans (by rw [←sq];apply le_add_self)
        · exact (mul_le_mul_of_nonneg_left (le_of_not_ge le) (show 0≤bankJac p g u from bot_le)).trans (by rw [←sq];apply le_self_add)
      · simp [P,Q,mask,mem]
    · simp [frameTrace,h]
  · rw [lintegral_add_left' (masked_single_meas S π p ε K kc.isClosed.measurableSet)];exact add_le_add (bm π ε ep) (bn π ε ep)
end EAC.ResultI.Weighted15.Fan
end
