module
public import SKColdPhysicalCutOpenAction
public import SKColdR102CoverAssembly

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold.Current
open Winding

theorem physicalLineCut_eq_original_open_pair {r D : ℕ} [NeZero r] {Γ h : ℝ}
    (hΓ : 0<Γ) (hh : 0<h) {K : ℝ→ℝ} (he : Function.Even K)
    {z : ℤ} (hz : z∈lineSites r D) :
    physicalLineCut (r:=r) Γ h K D z =
      ENNReal.ofReal (originalMeshPair Γ h (lineRetardedCut h D K)
        (fun i : LineMeshV r D=>h*(i.val:ℝ))
        ((lineMeshVertexEquiv r D).symm (lineRoot r D))
        ((lineMeshVertexEquiv r D).symm ⟨z,hz⟩)) := by
  unfold physicalLineCut lineWindingExpectation
  rw [dif_pos hz,originalMeshPair_eq hΓ hh]
  congr 1
  exact spinExpect_pair_transport (lineMeshVertexEquiv r D).symm
    (bondAction finiteLineSrc finiteLineDst (physicalLineJ Γ h K))
    (bondAction (meshSrc (LineMeshN r D)) (meshDst (LineMeshN r D))
      (openMeshJ Γ h (lineRetardedCut h D K) (fun i=>h*(i.val:ℝ))))
    (-(((LineMeshN r D+1:ℕ):ℝ)*(h^2*lineRetardedCut h D K 0)/2))
    (fun σ=>by rw [physicalLineCut_open_action Γ h hh he σ,sub_eq_add_neg])
    (lineRoot r D) ⟨z,hz⟩

/-- The actual cutoff-cover covariance is bounded by the original
    open zero-field renewal on every sufficiently fine mesh, uniformly
    over the cutoff radius, displacement, and all retained line tags.
    There is no comparison of a substituted/cropped target here. -/
theorem physicalLineCut_majorant_all_fine {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (hΓ : 0<Γ) (prior : RateP Γ μ) {K : ℝ→ℝ}
    (hI : Integrable K) (he : Function.Even K) (hn : ∀ t,0≤K t)
    (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ) :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∀ h : ℝ,0<h → h≤h₀ →
      ∀ (r D : ℕ) [NeZero r] (z : ℤ),
        physicalLineCut (r:=r) Γ h K D z≤physicalRenewal Γ K h z/ENNReal.ofReal h := by
  obtain ⟨h₀,h₀p,hmaj⟩ := original_open_mesh_majorant_all_fine prior hΓ hI he hn hm hs
  refine ⟨h₀,h₀p,?_⟩
  intro h hh hh₀ r D _ z
  by_cases hz : z∈lineSites r D
  · rw [physicalLineCut_eq_original_open_pair hΓ hh he hz]
    let v := lineMeshVertexEquiv r D
    let a := v.symm (lineRoot r D)
    let b := v.symm ⟨z,hz⟩
    change ENNReal.ofReal (originalMeshPair Γ h (lineRetardedCut h D K)
      (fun i=>h*(i.val:ℝ)) a b) ≤ _
    have hd : (b.val:ℤ)-(a.val:ℤ)=z := by
      unfold a b v
      rw [lineMesh_vertex_delta]
      change z-0=z
      simp
    have hcut (t : ℝ) : 0≤lineRetardedCut h D K t := by unfold lineRetardedCut; split <;> simp [hn]
    have hle (t : ℝ) : lineRetardedCut h D K t≤K t := by unfold lineRetardedCut; split <;> simp [hn]
    exact (ENNReal.ofReal_le_ofReal (originalMeshPair_monotone_bath hΓ hh hcut hle _ a b)).trans
      (hd ▸ hmaj h hh hh₀ _ a b)
  · simp [physicalLineCut,lineWindingExpectation,hz]

end SKCold.Current

namespace SKCold
open Winding Current

theorem physicalFixedWinding_cut_majorant {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (hΓ : 0<Γ) (prior : RateP Γ μ) (g : Grid) (r : ℕ→ℕ) (hr : ∀ m,0<r m)
    {K : ℝ→ℝ} (hI : Integrable K) (he : Function.Even K)
    (hn : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ)
    (z : ℕ→ℤ) :
    ∀ᶠ m in atTop, ∀ (k : ℤ) (n : ℕ),
      fixedWindingLineCut g r hr Γ K (windingSequence r z k) m n ≤
        physicalRenewal Γ K (g.step m) (windingSequence r z k m)/ENNReal.ofReal (g.step m) := by
  obtain ⟨h₀,h₀p,hmaj⟩ := physicalLineCut_majorant_all_fine hΓ prior hI he hn hm hs
  filter_upwards [g.fine.eventually (gt_mem_nhds h₀p)] with m hm
  intro k n
  let : NeZero (r m) := ⟨(hr m).ne'⟩
  exact hmaj (g.step m) (g.pos m) hm.le (r m) n (windingSequence r z k m)

end SKCold
end

#print axioms SKCold.Current.physicalLineCut_eq_original_open_pair
#print axioms SKCold.Current.physicalLineCut_majorant_all_fine
#print axioms SKCold.physicalFixedWinding_cut_majorant
