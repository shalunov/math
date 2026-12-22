module
public import StrictWeightedGrowth16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace EAC.ResultI.Weighted15.Shell16
variable {n:ℕ}
def effective (μ:Measure (Vec n))(D:Fin n→Vec n→ℝ):Set (Vec n):=⋃i,(posMeasure μ (D i)).support
theorem effective_closed (μ:Measure (Vec n))(D:Fin n→Vec n→ℝ):IsClosed (effective μ D):=
  isClosed_iUnion_of_finite (fun i=>(posMeasure μ (D i)).isClosed_support)
theorem zero_outside (μ:Measure (Vec n))(D:Fin n→Vec n→ℝ)(me:∀i,AEMeasurable (D i) μ)(nn:∀i x,0≤D i x):
    ∀ᵐx ∂μ,x∉effective μ D→∀i,D i x=0:=by
  have cover i:∀ᵐx ∂μ,ENNReal.ofReal (D i x)≠0→x∈(posMeasure μ (D i)).support:=
    (ae_withDensity_iff' (ENNReal.continuous_ofReal.aemeasurable.comp_aemeasurable (me i))).mp (Measure.support_mem_ae (μ:=posMeasure μ (D i)))
  filter_upwards [ae_all_iff.mpr cover] with x hx
  intro out i;by_contra non
  exact out (mem_iUnion.mpr ⟨i,hx i (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (nn i x) (Ne.symm non))).ne'⟩)
theorem matrix_outside (μ:Measure (Vec n))(D:Fin n→Vec n→ℝ)(M:Fin n→Fin n→Vec n→ℂ)(me:∀i,AEMeasurable (D i) μ)(nn:∀i x,0≤D i x)
    (minor:∀i j,∀ᵐx ∂μ,‖M i j x‖^2≤D i x*D j x):
    ∀ᵐx ∂μ,x∉effective μ D→∀i j,M i j x=0:=by
  filter_upwards [zero_outside μ D me nn,ae_all_iff.mpr (fun i=>ae_all_iff.mpr (minor i))] with x hx mx
  intro no i j
  have bd:=mx i j;rw [hx no i,zero_mul] at bd
  apply norm_eq_zero.mp;nlinarith [norm_nonneg (M i j x)]
theorem effective_integral {𝕜:Type*}[RCLike 𝕜](μ:Measure (Vec n))(D:Fin n→Vec n→ℝ)(h:Vec n→𝕜)(w:Vec n→𝕜)
    (hz:∀ᵐx ∂μ,x∉effective μ D→h x=0):
    (∫x,w x*h x ∂μ.restrict (effective μ D))=∫x,w x*h x ∂μ:=by
  rw [←integral_indicator (effective_closed μ D).measurableSet]
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  by_cases mem:x∈effective μ D
  · exact indicator_of_mem mem _
  · rw [indicator_of_notMem mem,hx mem,mul_zero]
theorem faithful_closed {μ:Measure (Vec (n+1))}{D:Fin (n+1)→Vec (n+1)→ℝ}{M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ}
    (cl:∀j,RowClosed μ (fun i=>M i j))(hz:∀ᵐx ∂μ,x∉effective μ D→∀i j,M i j x=0):
    ∀j,RowClosed (μ.restrict (effective μ D)) (fun i=>M i j):=by
  intro j f sm hc;convert cl j f sm hc using 1;apply Finset.sum_congr rfl;intro i _
  exact effective_integral μ D (M i j) (dz i f) (hz.mono fun _ h o=>h o i j)
theorem faithful_entries (K:RadiusLaw n)(μ:Measure (Vec (n+1)))(D:Fin (n+1)→Vec (n+1)→ℝ)(M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ)(β:ℝ)
    (W:EntryLaws K μ M β)(hz:∀ᵐx ∂μ,x∉effective μ D→∀i j,M i j x=0):
    EntryLaws K (μ.restrict (effective μ D)) M β:=by
  have rewrite(i j)(f:Vec (n+1)→ℂ):=effective_integral μ D (M i j) f (hz.mono fun _ h o=>h o i j)
  constructor
  · intro u i j g;rw [rewrite i j,rewrite i j];exact W.shift u i j g
  · intro c i j g;rw [rewrite i j,rewrite i j];exact W.scale c i j g
end EAC.ResultI.Weighted15.Shell16
end
