module
public import SKColdPhysicalPeriodizedAction

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ENNReal Classical
namespace SKCold.Current

variable {r : ℕ} [NeZero r]

/-- The literal finite-range free-line weights used in the physical
cover; a term outside the finite free interval is zero. -/
def physicalLineCut (Γ h : ℝ) (K : ℝ → ℝ) (n : ℕ) (z : ℤ) : ℝ≥0∞ :=
  let J := fun e : LineIndex (Fin n) r n =>
    if (finiteLineLabels (Fin n) r n e).1.2 =
      physicalDisp ((finiteLineLabels (Fin n) r n e).2:ℕ)
    then physicalDispJ Γ h K ((finiteLineLabels (Fin n) r n e).2:ℕ) else 0
  lineWindingExpectation J z

def physicalLineFreeCutSup (Γ h : ℝ) (K : ℝ → ℝ) (z : ℤ) : ℝ≥0∞ :=
  ⨆ n : ℕ, physicalLineCut (r := r) Γ h K n z

/-- Remove the infinite-range coefficient cutoff at a fixed physical mesh
on the genuine normalized circle side while keeping the actual cofinal
finite free-line upper witness explicit. This is not the continuum cover:
identifying each limit with the canonical line and passing the winding sum
still require the physical row domination / uniform winding argument. -/
theorem actual_summable_mesh_cover_to_freeCutSup {Γ h : ℝ}
    (hΓ : 0<Γ) (hh : 0<h) {K : ℝ → ℝ} (hI : Integrable K)
    (he : Function.Even K) (hn : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ)))
    (b : ZMod r) :
    ENNReal.ofReal (spinExpect
      (summablePeriodAction physicalDisp (physicalDispJ Γ h K)) (endpointParity 0 b)) ≤
        ∑' z : {z : ℤ // project r z=b}, physicalLineFreeCutSup (r := r) Γ h K z.val := by
  apply le_of_tendsto' (actual_periodized_cutoff_limit hh hI he hn hm b)
  intro n
  have hd (i : Fin n) : physicalDisp (i:ℕ)≤n := by
    have hi := i.isLt
    cases hv : i.val with
    | zero => simpa only [physicalDisp] using (show 1≤n by omega)
    | succ m => simp only [physicalDisp]; omega
  have hc := normalized_periodized_cutoff_cover (r := r) (D := n)
    (fun i : Fin n => physicalDisp i.val) hd
    (fun i => physicalDispJ_nonneg hΓ hh hn i.val) b
  refine hc.trans ?_
  apply ENNReal.tsum_le_tsum
  intro z
  exact le_iSup (fun n : ℕ => physicalLineCut (r := r) Γ h K n z.val) n

end SKCold.Current
end

#print axioms SKCold.Current.actual_summable_mesh_cover_to_freeCutSup
