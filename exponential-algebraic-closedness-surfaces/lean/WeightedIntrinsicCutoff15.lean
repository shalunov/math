module
public import WeightedTraceMass15
public import WeightedCutoffError15
public import WeightedGraphStokes15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped ENNReal Classical Function
namespace EAC.ResultI.Weighted15
variable {n e:ℕ}

def bankJac (p:Fin e→MvPolynomial (Fin n) ℂ) (g:Vec e→Vec n) (v:Vec e):ℝ≥0∞:=
  detDensity (fun w j=>eval (g w) (p j)) v

theorem bankJac_local (p:Fin e→MvPolynomial (Fin n) ℂ) (v:Vec e) (g h:Vec e→Vec n) (near:g=ᶠ[𝓝 v]h):
    bankJac p g v=bankJac p h v:=by
  have eq:(fun w j=>eval (g w) (p j))=ᶠ[𝓝 v](fun w j=>eval (h w) (p j)):=near.mono fun _ h=>by simp only [h]
  rw [bankJac,bankJac,detDensity,detDensity,eq.fderiv_eq]

/-- The singular-cutoff error for the intrinsic, monodromy-independent
integration current itself, not for an externally supplied chart partition. -/
theorem traced_cutoff_error (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (e+1))
    (π:Vec n→Vec e) (p q:Fin e→MvPolynomial (Fin n) ℂ) (j:Fin e) (nf:∃x∈S,eval x (p j)≠0)
    (K:Set (Vec n)) (compact:IsCompact K) (ε:ℕ→ℝ) (ep:∀i,0<ε i) (lim:Tendsto ε atTop (𝓝 0)):
    let Z:=fun m=>K∩{x | ‖eval x (p j)‖≤ε m}
    let L:=fun g v=> bankJac p g v * bankJac q g v
    Tendsto (fun m=>(ENNReal.ofReal (ε m))⁻¹*(∫⁻v,frameTrace S π (mask (Z m) L) v)) atTop (𝓝 0):=by
  intro Z L
  by_cases present:(frameBase S π).Nonempty
  · let B:=Classical.choice (partition_frame_base S π present)
    let α:=B.Index
    let s:=fun m a=>B.piece (Z m) a
    let g:=fun a:α=>B.g a.1 a.2
    have mz (m):MeasurableSet (Z m):=compact.isClosed.measurableSet.inter (isClosed_le (p j).continuous_eval.norm continuous_const).measurableSet
    have sp (m) (a:α):s m a⊆B.part a.1:=inter_subset_left
    have gf:=B.graphs
    have sep (m):Pairwise (Disjoint on fun a:α=>g a '' s m a):=
      pairwise_disjoint_mono gf.2.2.2 (fun a=>Set.image_mono (sp m a))
    have hit (m) (a:α):MapsTo (g a) (s m a) (S∩K):=fun x hx=>⟨gf.2.2.1 a (sp m a hx),hx.2.1⟩
    have loc:∀v g h,g=ᶠ[𝓝 v]h→L g v=L h v:=fun v g h eq=>by dsimp [L];rw [bankJac_local p v g h eq,bankJac_local q v g h eq]
    have meas (p:Fin e→MvPolynomial (Fin n) ℂ) (a:α):
        AEMeasurable (bankJac p (g a)) (volume.restrict (B.part a.1)):=
      detDensity_ae (B.opn a.1) (B.measurable a.1) (B.sub a.1) (contDiffOn_pi.mpr fun k=>holomorphic_projection_smooth (gf.1 a) (p k))
    have id (m):(∫⁻v,frameTrace S π (mask (Z m) L) v)=∑'a:α,∫⁻v in s m a,L (g a) v:=
      B.masked_lintegral (mz m) L loc (fun i j=>(meas p ⟨i,j⟩).mul (meas q ⟨i,j⟩))
    simp_rw [id]
    exact cutoff_jacobian_error S pr up p q j nf K compact (fun _ a=>B.Ω a.1) s (fun _=>g)
      (fun _ a=>B.opn a.1) (fun m a=>B.piece_meas (mz m) a) (fun m a=>(sp m a).trans (B.sub a.1))
      (fun _=>gf.1) (fun m a=>(gf.2.1 a).mono (sp m a)) hit sep ε ep lim (fun m i x hx=>hx.2.2)
  · have every (v:Vec e):¬Nonempty (FiberFrame S π v):=fun h=>present ⟨v,h⟩
    simp [frameTrace,every,tendsto_const_nhds]
end EAC.ResultI.Weighted15
end
