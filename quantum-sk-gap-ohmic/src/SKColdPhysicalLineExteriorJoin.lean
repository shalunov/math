module
public import SKColdPhysicalCutMajorant
public import SKColdOriginalExteriorDeletion

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold
open Winding Current

/-- The actual exterior-cropped physical covering term. If the mixed
pin is outside the finite unpinned line interval, the term is zero. -/
def finiteCropLine {r : ℕ} [NeZero r] (Γ h : ℝ) (K : ℝ→ℝ)
    (D : ℕ) (z : ℤ) (T : ℝ) : ℝ≥0∞ :=
  if hz : z∈lineSites r D then
    ENNReal.ofReal (openExteriorPair Γ h (lineRetardedCut h D K)
      ((lineMeshVertexEquiv r D).symm (lineRoot r D))
      ((lineMeshVertexEquiv r D).symm ⟨z,hz⟩) T)
  else 0

/-- Exterior-only retarded deletion of a literal term in the original
winding cover, uniformly in its actual finite volume and truncation. -/
theorem physical_line_exterior_all_fine
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ)
    {K : ℝ→ℝ} (hI : Integrable K) (he : Function.Even K) (hn : ∀ t,0≤K t)
    (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ) :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∀ h : ℝ, 0<h → h≤h₀ →
    ∀ (r D : ℕ) [NeZero r] (z : ℤ) (T : ℝ),
      physicalLineCut (r:=r) Γ h K D z≤finiteCropLine (r:=r) Γ h K D z T+
        mass (physicalBath K h)*
          (tail h T (physicalRenewal Γ K h)+
            tail h (T-|h*(z:ℝ)|) (physicalRenewal Γ K h)) := by
  obtain ⟨h₀,hh₀,hMaj⟩ := original_open_mesh_majorant_all_fine prior hΓ hI he hn hm hs
  refine ⟨h₀,hh₀,?_⟩
  intro h hh hf r D inst z T
  by_cases hz : z∈lineSites r D
  · rw [physicalLineCut_eq_original_open_pair hΓ hh he hz]
    unfold finiteCropLine
    rw [dif_pos hz]
    let v := lineMeshVertexEquiv r D
    let a := v.symm (lineRoot r D)
    let b := v.symm ⟨z,hz⟩
    have hd : (b.val:ℤ)-(a.val:ℤ)=z := by
      unfold a b v
      rw [lineMesh_vertex_delta]
      change z-0=z
      simp
    have hd' : (b.val:ℝ)-a.val=(z:ℝ) := by exact_mod_cast hd
    rw [← hd']
    let B := lineRetardedCut h D K
    have hBn (s : ℝ) : 0≤B s := by simp [B,lineRetardedCut]; split <;> simp [hn]
    have hBK (s : ℝ) : B s≤K s := by simp only [B,lineRetardedCut]; split <;> simp [hn]
    have hBe : Function.Even B := fun x=>by simp only [B,lineRetardedCut,abs_neg,he x]
    exact original_open_exterior_deletion_at_mesh hΓ hh he hBe hBn hBK
      (hMaj h hh hf) (LineMeshN r D) a b T
  · simp [physicalLineCut,lineWindingExpectation,hz]

end SKCold
end

#print axioms SKCold.physical_line_exterior_all_fine
