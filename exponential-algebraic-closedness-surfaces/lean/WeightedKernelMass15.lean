module
public import WeightedTraceMeasure15
public import Mathlib.MeasureTheory.Measure.WithDensity
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Measure MvPolynomial
open scoped ENNReal Classical Function
namespace EAC.ResultI.Weighted15
variable {e n:ℕ}

/-- Pushforward area domination for arbitrary nonnegative target kernels;
the single algebraic degree constant works for all measurable ambient cuts
and all smoothings, without a bounded support assumption on the kernel. -/
theorem trace_projected_kernel (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (e+1))
    (p:Fin e→MvPolynomial (Fin n) ℂ):
    ∃D:ℕ,∀(π:Vec n→Vec e) (B:TraceBank S π) (K:Set (Vec n)),MeasurableSet K→
    ∀(h:Vec e→ℝ≥0∞),Measurable h→
      (∑'a:B.Index,∫⁻v in B.piece K a,
        bankJac p (B.g a.1 a.2) v^2*h (projected p (B.g a.1 a.2) v))≤(D:ℝ≥0∞)*∫⁻w,h w:=by
  obtain ⟨D,bd⟩:=projected_area_domination S pr up p
  refine ⟨D,?_⟩
  intro π B K mk h mh
  let α:=B.Index
  let g:=fun a:α=>B.g a.1 a.2
  let s:=fun a:α=>B.piece K a
  let F:=fun a:α=>projected p (g a)
  let G:=fun a:α=>(s a).indicator (F a)
  let μ:=fun a:α=>(volume:Measure (Vec e)).restrict (s a)
  let J:=fun (a:α) v=>bankJac p (g a) v^2
  let ν:=fun a:α=>(μ a).withDensity (J a)
  let σ:=Measure.sum (fun a:α=>(ν a).map (G a))
  have ms:=B.piece_meas mk
  have sp (a:α):s a⊆B.part a.1:=inter_subset_left
  have sub (a:α):s a⊆B.Ω a.1:=(sp a).trans (B.sub a.1)
  have sm (a:α):ContDiffOn ℂ 1 (F a) (B.Ω a.1):=contDiffOn_pi.mpr fun j=>holomorphic_projection_smooth (B.graphs.1 a) (p j)
  have mj (a:α):AEMeasurable (J a) (μ a):=(detDensity_ae (B.opn a.1) (ms a) (sub a) (sm a)).pow_const 2
  have mg (a:α):Measurable (G a):= (ContinuousOn.measurable_piecewise ((sm a).continuousOn.mono (sub a)) continuousOn_const (ms a))
  have ne (a:α):G a=ᵐ[μ a]F a:=(ae_restrict_iff' (ms a)).mpr (ae_of_all _ fun x hx=>indicator_of_mem hx _)
  have dom:σ≤(D:ℝ≥0∞) • (volume:Measure (Vec e)):=by
    apply Measure.le_iff.mpr;intro T mt
    let t:=fun a:α=>s a∩(G a)⁻¹' T
    have z (a:α):(ν a).map (G a) T=∫⁻v in t a,J a v:=by
      rw [Measure.map_apply (mg a) mt,withDensity_apply _ ((mg a) mt),Measure.restrict_restrict ((mg a) mt),inter_comm]
    have b:=bd (fun a:α=>B.Ω a.1) t g (fun a=>B.opn a.1)
      (fun a=>(ms a).inter ((mg a) mt)) (fun a=>inter_subset_left.trans (sub a))
      B.graphs.1 (fun a=>(B.graphs.2.1 a).mono (inter_subset_left.trans (sp a)))
      (fun a u hu=>B.graphs.2.2.1 a (sp a hu.1))
      (pairwise_disjoint_mono B.graphs.2.2.2 (fun a=>image_mono (inter_subset_left.trans (sp a))))
      T mt (fun a u hu=>by have eq:G a u=F a u:=indicator_of_mem hu.1 _;change F a u∈T;rw [←eq];exact hu.2)
    rw [Measure.sum_apply _ mt,Measure.smul_apply];simp only [z];exact b
  have eq (a:α):(∫⁻w,h w ∂((ν a).map (G a)))=∫⁻v in s a,J a v*h (F a v):=by
    rw [lintegral_map mh (mg a)]
    change (∫⁻v,(h∘G a) v ∂(μ a).withDensity (J a))=_
    rw [lintegral_withDensity_eq_lintegral_mul₀ (mj a) (mh.comp (mg a)).aemeasurable]
    exact lintegral_congr_ae (ne a |>.mono fun x hx=>by change J a x*h (G a x)=_;rw [hx])
  have b:=lintegral_mono' dom (le_refl h)
  rw [lintegral_sum_measure,lintegral_smul_measure] at b
  simpa only [eq,smul_eq_mul] using b
end EAC.ResultI.Weighted15
end
