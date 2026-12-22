module
public import WeightedAmbientRows15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal Function
namespace EAC.ResultI.Weighted15
open StrictCone (dZ axis)
variable {e n r:ℕ}

theorem frameTrace_meas (S:Set (Vec n)) (π:Vec n→Vec e)
    {M:Type*} [AddCommMonoid M] [MeasurableSpace M] [MeasurableAdd₂ M] (L:(Vec e→Vec n)→Vec e→M)
    (loc:∀v f g,f=ᶠ[𝓝 v]g→L f v=L g v)
    (meas:∀(B:TraceBank S π) i j,AEMeasurable (L (B.g i j)) (volume.restrict (B.part i))):
    AEMeasurable (frameTrace S π L) volume:=by
  let T:=frameBase S π
  have m:MeasurableSet T:=(frameBase_open S π).measurableSet
  have off:∀u∉T,frameTrace S π L u=0:=fun u h=>by simp [frameTrace,show ¬Nonempty (FiberFrame S π u) from h]
  have outside:AEMeasurable (frameTrace S π L) (volume.restrict Tᶜ):=
    aemeasurable_const.congr ((ae_restrict_iff' m.compl).mpr (ae_of_all _ fun x hx=>(off _ hx).symm))
  by_cases h:T.Nonempty
  · let B:=Classical.choice (partition_frame_base S π h)
    have part (i:ℕ):AEMeasurable (frameTrace S π L) (volume.restrict (B.part i)):=by
      have ee:(fun v=>∑j:B.J i,L (B.g i j) v)=ᵐ[volume.restrict (B.part i)]frameTrace S π L:=
        (ae_restrict_iff' (B.measurable i)).mpr (ae_of_all _ fun v hv=>by
          let F:FiberFrame S π v:=⟨B.J i,B.g i,(B.opn i).eventually_mem (B.sub i hv) |>.mono (fun y hy=>B.charts i y hy)⟩
          exact (frameTrace_eq L loc F).symm)
      exact (Finset.aemeasurable_fun_sum _ (fun j _=>meas B i j)).congr ee
    have inside:AEMeasurable (frameTrace S π L) (volume.restrict T):=by rw [show T=⋃i,B.part i from B.cover];exact .iUnion part
    simpa using aemeasurable_union_iff.mpr ⟨inside,outside⟩
  · have eq:frameTrace S π L=fun _=>0:=funext fun u=>off u (fun mem=>h ⟨u,mem⟩)
    rw [eq];exact aemeasurable_const

theorem pair_meas (S:Set (Vec n)) (π:Vec n→Vec e) (K:Set (Vec n)) (mk:MeasurableSet K)
    (p q:Fin e→MvPolynomial (Fin n) ℂ):AEMeasurable (frameTrace S π (mask K (fun g u=>bankJac p g u*bankJac q g u))) volume:=by
  apply frameTrace_meas; · intro v f g eq;simp only [mask,eq.self_of_nhds,bankJac_local p v f g eq,bankJac_local q v f g eq]
  intro B i j
  let a:B.Index:=⟨i,j⟩
  let L:=fun g v=>bankJac p g v*bankJac q g v
  have jac (p:Fin e→MvPolynomial (Fin n) ℂ):AEMeasurable (bankJac p (B.g i j)) (volume.restrict (B.part i)):=
    detDensity_ae (B.opn i) (B.measurable i) (B.sub i) (contDiffOn_pi.mpr fun k=>holomorphic_projection_smooth (B.graphs.1 a) (p k))
  apply (((jac p).mul (jac q)).indicator (B.piece_meas mk a)).congr
  apply (ae_restrict_iff' (B.measurable i)).mpr (ae_of_all _ ?_);intro x hx
  by_cases hz:B.g i j x∈K <;> simp [TraceBank.piece,mask,a,hx,hz]

theorem bdry_meas (S:Set (Vec n)) (π:Vec n→Vec (r+1)) (ψ:Vec n→ℂ) (sm:ContDiff ℝ 1 ψ)
    (p:Fin r→MvPolynomial (Fin n) ℂ) (q:Fin (r+1)→MvPolynomial (Fin n) ℂ):AEMeasurable (frameTrace S π (graphBdry ψ p q)) volume:=by
  apply frameTrace_meas _ _ _ (graphBdry_local ψ p q)
  intro B i j
  apply ContinuousOn.aemeasurable _ (B.measurable i)
  intro x hx
  have an:= (B.charts i x (B.sub i hx)).1 j
  apply ContinuousAt.continuousWithinAt
  have eq:graphBdry ψ p q (B.g i j)=ᶠ[𝓝 x]fun y=>∑k,(-1:ℂ)^k.val*dZ (graphFlux ψ p q k (B.g i j)) y (axis k):=
    an.eventually_analyticAt.mono fun y ha=>(graph_div ψ sm p q ha).symm
  apply ContinuousAt.congr_of_eventuallyEq _ eq
  apply tendsto_finsetSum;intro k _
  apply ContinuousAt.const_mul
  have df:ContinuousAt (fderiv ℝ (graphFlux ψ p q k (B.g i j))) x:=(graphFlux_c1 ψ sm p q k an).continuousAt_fderiv one_ne_zero
  exact ((df.clm_apply continuousAt_const).sub ((df.clm_apply continuousAt_const).const_mul _)).div_const _
end EAC.ResultI.Weighted15
end
