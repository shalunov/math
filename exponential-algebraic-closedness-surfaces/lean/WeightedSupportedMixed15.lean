module
public import WeightedTraceFlux15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Measure Matrix Module MvPolynomial
open scoped ComplexConjugate Classical
namespace EAC.ResultI.Weighted15
open StrictCone (dZ axis)
variable {n d r:ℕ}

theorem trace_off {M:Type*} [AddCommMonoid M] (S:Set (Vec n)) (π:Vec n→Vec d) (L:(Vec d→Vec n)→Vec d→M)
    (loc:∀u g h,g=ᶠ[𝓝 u]h→L g u=L h u) (u:Vec d)
    (off:∀(g:Vec d→Vec n),AnalyticAt ℂ g u→g u∈S→π (g u)=u→L g u=0):frameTrace S π L u=0:=by
  by_cases hh:Nonempty (FiberFrame S π u)
  · let F:=Classical.choice hh
    rw [frameTrace_eq _ loc F]
    apply Finset.sum_eq_zero;intro i _
    have h:F.g i u∈S∩π ⁻¹' {u}:=F.good.self_of_nhds.2.2 ▸ mem_range_self i
    exact off _ (F.good.self_of_nhds.1 i) h.1 h.2
  · simp [frameTrace,hh]

/-- Full monodromy-invariant Stokes for mixed polynomial differentials when
the compactly supported scalar vanishes near the ramified fibers. -/
theorem supported_mixed_stokes (S:Set (Vec n)) (closed:IsClosed S) (π:Vec n→Vec (r+1)) (cp:Continuous π)
    (ψ:Vec n→ℂ) (sm:ContDiff ℝ 1 ψ) (hs:HasCompactSupport ψ)
    (p:Fin r→MvPolynomial (Fin n) ℂ) (q:Fin (r+1)→MvPolynomial (Fin n) ℂ)
    (atlas:∀x∈S,x∈tsupport ψ→Nonempty (FiberFrame S π (π x))):
    (∫u,frameTrace S π (graphBdry ψ p q) u)=0:=by
  let K:=π '' (tsupport ψ∩S)
  have kc:IsCompact K:=(hs.inter_right closed).image cp
  let F (j:Fin (r+1)):=frameTrace S π (graphFlux ψ p q j)
  have fzero (j:Fin (r+1)) (u:Vec (r+1)) (out:u∉K):F j u=0:=by
    apply trace_off S π _ (graphFlux_local ψ p q j)
    intro g ag hit eq
    have no:g u∉tsupport ψ:=fun h=>out ⟨g u,⟨h,hit⟩,eq⟩
    simp [graphFlux,mixedFlux,image_eq_zero_of_notMem_tsupport no]
  have nearzero (j:Fin (r+1)) (u:Vec (r+1)) (out:u∉K):F j=ᶠ[𝓝 u](fun _=>0):=
    (show ∀ᶠ y in 𝓝 u,y∉K from kc.isClosed.isOpen_compl.mem_nhds out).mono (fun y h=>fzero j y h)
  have smooth (j:Fin (r+1)):ContDiff ℝ 1 (F j):=by
    apply contDiff_iff_contDiffAt.mpr;intro u
    by_cases h:u∈K
    · obtain ⟨x,⟨hx,xs⟩,rfl⟩:=h
      let A:=Classical.choice (atlas x xs hx)
      exact (ContDiffAt.sum (fun i _=>graphFlux_c1 ψ sm p q j (A.good.self_of_nhds.1 i))).congr_of_eventuallyEq
        (frameTrace_local _ (graphFlux_local ψ p q j) A)
    · exact contDiffAt_const.congr_of_eventuallyEq (nearzero j u h)
  have supp (j:Fin (r+1)):HasCompactSupport (F j):=HasCompactSupport.intro kc (fzero j)
  have id (u:Vec (r+1)):frameTrace S π (graphBdry ψ p q) u=∑j,(-1:ℂ)^j.val*dZ (F j) u (axis j):=by
    by_cases h:u∈K
    · obtain ⟨x,⟨hx,xs⟩,rfl⟩:=h
      let A:=Classical.choice (atlas x xs hx)
      have eq (j:Fin (r+1)):F j=ᶠ[𝓝 (π x)] fun y=>∑i:A.J,graphFlux ψ p q j (A.g i) y:=frameTrace_local _ (graphFlux_local ψ p q j) A
      have dz (j:Fin (r+1)):dZ (F j) (π x) (axis j)=∑i:A.J,dZ (graphFlux ψ p q j (A.g i)) (π x) (axis j):=by
        have z:=dZ_sum Finset.univ (fun i:A.J=>graphFlux ψ p q j (A.g i)) (π x) (axis j)
          (fun i _=>(graphFlux_c1 ψ sm p q j (A.good.self_of_nhds.1 i)).differentiableAt one_ne_zero)
        simpa only [dZ,←(eq j).fderiv_eq] using z
      rw [frameTrace_eq _ (graphBdry_local ψ p q) A]
      simp_rw [dz,Finset.mul_sum];rw [Finset.sum_comm];apply Finset.sum_congr rfl
      intro i _;exact (graph_div ψ sm p q (A.good.self_of_nhds.1 i)).symm
    · have vanish:frameTrace S π (graphBdry ψ p q) u=0:=by
        apply trace_off S π _ (graphBdry_local ψ p q)
        intro g ag hit eq
        have no:g u∉tsupport ψ:=fun hz=>h ⟨g u,⟨hz,hit⟩,eq⟩
        have ff:fderiv ℝ (ψ∘g) u=0:=by
          have o:ψ∘g=ᶠ[𝓝 u](fun _=>0):=ag.continuousAt.tendsto.eventually (notMem_tsupport_iff_eventuallyEq.mp no)
          rw [o.fderiv_eq];simp
        simp [graphBdry,mixedBdry,dZ,ff]
      rw [vanish]
      have dz (j):fderiv ℝ (F j) u=0:=by rw [(nearzero j u h).fderiv_eq];simp
      simp [dZ,dz]
  have di (j:Fin (r+1)):Integrable (fun u=>dZ (F j) u (axis j)) volume:=by
    have a (v:Vec (r+1)):Integrable (fun u=>fderiv ℝ (F j) u v) volume:=
      (((smooth j).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport ((supp j).fderiv_apply (𝕜:=ℝ) v)
    exact ((a _).sub ((a _).const_mul _)).div_const _
  simp_rw [id]
  rw [integral_finsetSum _ (fun j _=>(di j).const_mul _)]
  simp_rw [integral_const_mul,compact_dZ (smooth _) (supp _) _];simp
end EAC.ResultI.Weighted15
end
