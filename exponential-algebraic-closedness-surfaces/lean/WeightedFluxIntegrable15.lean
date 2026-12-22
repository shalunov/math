module
public import WeightedRadialTest15
public import Mathlib.MeasureTheory.Integral.Bochner.Set
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace EAC.ResultI.Weighted15

theorem shell_left_bound {f:ℝ→ℝ} (c:Continuous f) {t:ℝ} (left:∀x≤t,f x=f t) :
    ∃K:ℝ,∀x≤0,|f x|≤K := by
  obtain ⟨K,hK⟩:=(isCompact_Icc (a:=min t 0) (b:=0)).bddAbove_image c.abs.continuousOn
  refine ⟨max |f t| K,fun x hx=>?_⟩
  rcases le_total x t with l|l
  · rw [left _ l];exact le_max_left .. 
  · exact (hK (Set.mem_image_of_mem _ (show x∈Icc (min t 0) 0 from ⟨(min_le_left ..).trans l,hx⟩))).trans (le_max_right ..)

theorem shell_test_products {μ:Measure ℝ} (supp:∀ᵐ y ∂μ,y≤0) {g f:ℝ→ℝ}
    (tg:ShellTest g) (hf:Integrable f μ) :
    Integrable (fun y=>g y*f y) μ ∧ Integrable (fun y=>deriv g y*f y) μ := by
  obtain ⟨sm,⟨K,bd⟩,t,left⟩:=tg
  have dc:=sm.continuous_deriv (by simp)
  have de (x:ℝ) (h:x<t):deriv g x=0:=by
    have eq:g =ᶠ[𝓝 x] (fun _=>g t):=(eventually_lt_nhds h).mono fun y hy=>left y hy.le
    rw [eq.deriv_eq];simp
  obtain ⟨D,dD⟩:=shell_left_bound dc (t:=t-1) (fun x hx=>by rw [de x (by linarith),de (t-1) (by linarith)])
  refine ⟨hf.bdd_mul sm.continuous.aestronglyMeasurable (ae_of_all μ fun y=>bd y),
    hf.bdd_mul dc.aestronglyMeasurable (supp.mono fun y hy=>dD y hy)⟩

def firstFlux (β:ℝ) (w E C:ℝ→ℝ) (y:ℝ):ℝ :=
    (β*w y+deriv w y)*E y-deriv w y*C y

def secondFlux (β:ℝ) (v C F:ℝ→ℝ) (y:ℝ):ℝ :=
    (β*v y+deriv v y)*C y+(v y-deriv v y)*F y

theorem shell_flux_integrable {μ:Measure ℝ} (supp:∀ᵐ y ∂μ,y≤0) {g E C F:ℝ→ℝ}
    (β:ℝ) (tg:ShellTest g) (ie:Integrable E μ) (ic:Integrable C μ) (iff:Integrable F μ) :
    Integrable (firstFlux β g E C) μ ∧ Integrable (secondFlux β g C F) μ := by
  obtain ⟨ge,de⟩:=shell_test_products supp tg ie
  obtain ⟨gc,dc⟩:=shell_test_products supp tg ic
  obtain ⟨gf,df⟩:=shell_test_products supp tg iff
  constructor
  · exact (((ge.const_mul β).add de).sub dc).congr (ae_of_all μ fun y=>by simp [firstFlux];ring)
  · exact (((gc.const_mul β).add dc).add (gf.sub df)).congr (ae_of_all μ fun y=>by simp [secondFlux];ring)
end EAC.ResultI.Weighted15
end
