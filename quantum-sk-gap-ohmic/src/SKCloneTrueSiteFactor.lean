module
public import SKOriginalSiteProduct
public import SKCloneGroupNormalizedEvent

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {I R : Type} {Ω : Type*} [Fintype I] [Fintype R] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Flatten a finite array by its *ordered* index, keeping every
Gaussian/spin coordinate, including coincident labels. -/
def cloneMatrixFlatten : (I→R→Ω) ≃ᵐ (I×R→Ω) :=
  ⟨⟨fun x ij=>x ij.1 ij.2, fun x i r=>x (i,r), fun _=>rfl,fun x=>funext (by rintro ⟨i,r⟩;rfl)⟩,
    Measurable.of_eval fun j=>(measurable_pi_apply j.2).comp (measurable_pi_apply j.1),
    Measurable.of_eval fun i=>Measurable.of_eval fun r=>measurable_pi_apply (i,r)⟩

theorem clone_matrix_flatten_product :
    (Measure.pi (fun _ : I=>Measure.pi (fun _ : R=>μ))).map
      (cloneMatrixFlatten : (I→R→Ω)→(I×R→Ω)) =
      Measure.pi (fun _ : I×R=>μ) := by
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply cloneMatrixFlatten.measurable (MeasurableSet.univ_pi hS)]
  have he : (cloneMatrixFlatten : (I→R→Ω)→(I×R→Ω)) ⁻¹' Set.univ.pi S =
      Set.univ.pi (fun i=>Set.univ.pi (fun r=>S (i,r))) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_univ_pi]
    constructor
    · intro h i r
      exact h (i,r)
    · rintro h ⟨i,r⟩
      exact h i r
  rw [he,Measure.pi_pi,Fintype.prod_prod_type]
  simp_rw [Measure.pi_pi]

theorem clone_matrix_transpose_product :
    (Measure.pi (fun _ : R=>Measure.pi (fun _ : I=>μ))).map
      (fun x : R→I→Ω=>fun i r=>x r i) =
      Measure.pi (fun _ : I=>Measure.pi (fun _ : R=>μ)) := by
  apply (cloneMatrixFlatten (I:=I) (R:=R) (Ω:=Ω)).measurableEmbedding.map_injective
  have hT : Measurable (fun x : R→I→Ω=>fun i r=>x r i) :=
    Measurable.of_eval fun i=>Measurable.of_eval fun r=>
      (measurable_pi_apply i).comp (measurable_pi_apply r)
  rw [clone_matrix_flatten_product,Measure.map_map cloneMatrixFlatten.measurable hT]
  have he : (cloneMatrixFlatten : (I→R→Ω)→(I×R→Ω)) ∘ (fun x : R→I→Ω=>fun i r=>x r i) =
      (fun z : R×I→Ω=>fun ij : I×R=>z ij.swap) ∘ cloneMatrixFlatten := rfl
  have hS : Measurable (fun z : R×I→Ω=>fun ij : I×R=>z ij.swap) :=
    Measurable.of_eval (fun ij=>measurable_pi_apply ij.swap)
  rw [he,← Measure.map_map hS
    (cloneMatrixFlatten (I:=R) (R:=I) (Ω:=Ω)).measurable,clone_matrix_flatten_product]
  symm
  apply Measure.pi_eq
  intro S hS'
  rw [Measure.map_apply hS (MeasurableSet.univ_pi hS')]
  have he' : (fun z : R×I→Ω=>fun ij : I×R=>z ij.swap) ⁻¹' Set.univ.pi S =
      Set.univ.pi (fun ji : R×I=>S ji.swap) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_univ_pi]
    constructor
    · intro h ji
      exact h ji.swap
    · intro h ij
      exact h ij.swap
  rw [he',Measure.pi_pi]
  exact (Equiv.prodComm R I).prod_comp (fun ij : I×R=>μ (S ij))

variable {n : ℕ} {Γ β : ℝ}

/-- The actual d observed free tapes, on the same physical site and
clock rail map, become independent *site panels*; at each site the
panel consists of all d physical one-spin free paths. -/
theorem clone_actual_free_site_panel_product (hΓ : 0≤Γ) (hβ : 0<β) :
    (cloneFreeGroup n R Γ β).map
      (fun p : R→History n=>fun i : Fin n=>fun r : R=>ProjectedOverlap.siteHistory β n (p r) i) =
      Measure.pi (fun _ : Fin n=>Measure.pi (fun _ : R=>(freeLoops 1 Γ β).map (rail β))) := by
  have := free_prob hΓ hβ n
  have := free_prob hΓ hβ 1
  let ν := (freeLoops 1 Γ β).map (rail β)
  have hν : IsProbabilityMeasure ν := ((Measure.isProbabilityMeasure_map_iff (rail_m β).aemeasurable).2 inferInstance)
  have (r : R) : IsProbabilityMeasure ((freeLoops n Γ β).map (ProjectedOverlap.siteHistory β n)) :=
    ((Measure.isProbabilityMeasure_map_iff (ProjectedOverlap.siteHistory_meas β n).aemeasurable).2 inferInstance)
  have h₁ : Measurable (fun p : R→History n=>fun r=>ProjectedOverlap.siteHistory β n (p r)) :=
    Measurable.of_eval fun r=>(ProjectedOverlap.siteHistory_meas β n).comp (measurable_pi_apply r)
  have h₂ : Measurable (fun p : R→Fin n→Rail 1=>fun i : Fin n=>fun r : R=>p r i) :=
    Measurable.of_eval fun i=>Measurable.of_eval fun r=>
      (measurable_pi_apply i).comp (measurable_pi_apply r)
  change (Measure.pi (fun _ : R=>freeLoops n Γ β)).map
    ((fun p : R→Fin n→Rail 1=>fun i : Fin n=>fun r : R=>p r i) ∘
      (fun p : R→History n=>fun r=>ProjectedOverlap.siteHistory β n (p r))) = _
  rw [← Measure.map_map h₂ h₁,Measure.pi_map_pi (fun _=>(ProjectedOverlap.siteHistory_meas β n).aemeasurable)]
  simp_rw [ProjectedOverlap.free_site_product hΓ hβ n]
  exact clone_matrix_transpose_product (μ:=ν)

/-- Removing the group overlap constraint at the field endpoint,
the exact spatial product factor holds even when a single site
test couples all replica paths. No factorization in replica labels
is made for that coupled test. -/
theorem clone_actual_free_site_exponential_factor (hΓ : 0≤Γ) (hβ : 0<β)
    (F : Fin n→(R→Rail 1)→ℝ) (hF : ∀ i,Measurable (F i)) :
    (∫ p : R→History n,Real.exp (∑ i,F i (fun r=>ProjectedOverlap.siteHistory β n (p r) i))
      ∂cloneFreeGroup n R Γ β) =
      ∏ i,∫ p,Real.exp (F i p)
        ∂Measure.pi (fun _ : R=>(freeLoops 1 Γ β).map (rail β)) := by
  have := free_prob hΓ hβ 1
  have : IsProbabilityMeasure ((freeLoops 1 Γ β).map (rail β)) :=
    ((Measure.isProbabilityMeasure_map_iff (rail_m β).aemeasurable).2 inferInstance)
  let ψ := fun p : R→History n=>fun i : Fin n=>fun r : R=>ProjectedOverlap.siteHistory β n (p r) i
  have hψ : Measurable ψ := Measurable.of_eval fun i=>Measurable.of_eval fun r=>
    (measurable_pi_apply i).comp ((ProjectedOverlap.siteHistory_meas β n).comp (measurable_pi_apply r))
  have he : Measurable (fun p : Fin n→R→Rail 1=>Real.exp (∑ i,F i (p i))) :=
    (Finset.measurable_fun_sum _ fun i _=>(hF i).comp (measurable_pi_apply i)).exp
  change (∫ p : R→History n,Real.exp (∑ i,F i (ψ p i)) ∂cloneFreeGroup n R Γ β)=_
  rw [← integral_map hψ.aemeasurable he.aestronglyMeasurable,
    clone_actual_free_site_panel_product hΓ hβ]
  simp_rw [Real.exp_sum]
  exact integral_fintype_prod_eq_prod (fun i p=>Real.exp (F i p))

end SK
end
end
#print axioms SK.clone_actual_free_site_panel_product
#print axioms SK.clone_actual_free_site_exponential_factor
