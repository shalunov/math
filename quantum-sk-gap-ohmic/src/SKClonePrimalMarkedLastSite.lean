module
public import SKClonePrimalMarkedFiberIdentity
public import SKRRestoredPath
public import SKBlockProof
public import SKOriginalMarkedSite

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
namespace SK

set_option maxHeartbeats 1800000

variable {Γ β : ℝ} {n : ℕ}

/-- The original fixed external mark is left on each of the old sites
when deleting the last site. No tilt from the unmarked thermodynamic law. -/
def clonePrimalMarkedDeleted (Γ β : ℝ) (K : Kern) (J : Sample n) :=
  reweight (freeLoops n Γ β) (fun p => bathAction β J p + localMark β K p)

def clonePrimalMarkedRow (β : ℝ) (K : Kern) (g : Fin n → ℝ) (z : Duo n 1) :=
  rowAction β g z + localMark β K z.2

def clonePrimalMarkedLastMass (Γ β : ℝ) (K : Kern) (g : Fin n → ℝ) :=
  rawSite (freeLoops 1 Γ β) (clonePrimalMarkedRow β K g)

def clonePrimalMarkedLastSite (Γ β : ℝ) (K : Kern) (g : Fin n → ℝ) (p : History n) :=
  reweight (freeLoops 1 Γ β) (fun t => clonePrimalMarkedRow β K g (p,t))

theorem clone_primal_marked_bath_tame (β : ℝ) (K : Kern) (J : Sample n) :
    Tame (fun p => bathAction β J p + localMark β K p) :=
  tame_add (bath_action_tame β J) (local_tilt_tame β K n)

theorem clone_primal_marked_row_tame (β : ℝ) (K : Kern) (g : Fin n → ℝ) :
    Tame (clonePrimalMarkedRow β K g) :=
  tame_add (row_action_tame β g)
    (pair_tame (local_tilt_tame β K 1) measurable_snd)

theorem clone_primal_marked_restoration_positive (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) (J : Sample n) (g : Fin n → ℝ) :
    IsProbabilityMeasure (clonePrimalMarkedDeleted Γ β K J) ∧
    (∀ p, IsProbabilityMeasure (clonePrimalMarkedLastSite Γ β K g p) ∧
      0 < clonePrimalMarkedLastMass Γ β K g p) ∧
    0 < ∫ p, clonePrimalMarkedLastMass Γ β K g p ∂clonePrimalMarkedDeleted Γ β K J := by
  have := free_prob hg hb n
  have := free_prob hg hb 1
  have t := clone_primal_marked_row_tame β K g
  exact ⟨reweight_prob _ (clone_primal_marked_bath_tame β K J), fun p =>
    ⟨reweight_prob _ (tame_row t p),expo_pos (tame_row t p)⟩,
    site_denominator_positive (clone_primal_marked_bath_tame β K J) t⟩

theorem clone_primal_marked_law_as_reweight (Γ β : ℝ) (K : Kern) (g : Sample n) :
    clonePanelMarked Γ β 0 K g = reweight (freeLoops n Γ β)
      (fun p => Gaction β g p + localMark β K p) := by
  simp [clonePanelMarked,volumeZ,pathWeight,markTerm,localMark,reweight,expoZ]

theorem clone_primal_marked_score_split (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) (g : Sample (n+1)) {F : Rail (n+1) → ℝ} (f : Tame F) :
    (∫ p, F (rail β p) ∂clonePanelMarked Γ β 0 K g) =
      (∫ z : Duo n 1, Real.exp (linear (together β z) g +
        railMark K (stitch β z)) * F (stitch β z) ∂freePair n 1 Γ β) /
      (∫ z : Duo n 1, Real.exp (linear (together β z) g +
        railMark K (stitch β z)) ∂freePair n 1 Γ β) := by
  have := free_prob hg hb (n+1)
  have u := tame_add (rail_score_tame β g)
    (ProjectedOverlap.rail_mark_tame K (n+1))
  have v : Tame (fun p => Gaction β g p + localMark β K p) :=
    tame_add (tame_sum (F:=fun i p => clockCoeff β p i * g i) fun i =>
      tame_mul (site_tame β i) (tame_const _)) (local_tilt_tame β K (n+1))
  have r (L : Rail (n+1) → ℝ) (w : Tame L) :
      (∫ p, L (rail β p) ∂freeLoops (n+1) Γ β) =
        ∫ z : Duo n 1, L (stitch β z) ∂freePair n 1 Γ β := by
    rw [← integral_map (rail_m _).aemeasurable w.1.aestronglyMeasurable,free_block_law hg hb n 1,
      integral_map (stitch_m _).aemeasurable w.1.aestronglyMeasurable]
  rw [clone_primal_marked_law_as_reweight,reweight_int v,expoZ]
  have a (p : History (n+1)) :
      Gaction β g p + localMark β K p = railScore β g (rail β p) + railMark K (rail β p) := by
    rw [railScore,rails_eq hb.le,railMark_eq hb.le]; rfl
  simp_rw [a]
  exact congrArg₂ (· / ·) (r _ (tame_mul (tame_exp u) f)) (r _ (tame_exp u))

/-- Literal samplewise normalized marked restoration: the same K
appears on each retained site and on the restored last-site prior.
Only the last-site mass reweights the deleted marked bath. -/
theorem clone_primal_marked_restore_original (hg : 0≤Γ) (hb : 0<β)
    (hn : 0<n) (K : Kern) (g : Sample (n+1)) {F : Rail (n+1) → ℝ} (f : Tame F) :
    (∫ p, F (rail β p) ∂clonePanelMarked Γ β 0 K g) =
      (∫ p, clonePrimalMarkedLastMass Γ β K (freshRow g) p *
        (∫ t, F (stitch β (p,t)) ∂clonePrimalMarkedLastSite Γ β K (freshRow g) p)
        ∂clonePrimalMarkedDeleted Γ β K (bathBonds g)) /
      (∫ p, clonePrimalMarkedLastMass Γ β K (freshRow g) p
        ∂clonePrimalMarkedDeleted Γ β K (bathBonds g)) := by
  have := free_prob hg hb n
  have := free_prob hg hb 1
  rw [clone_primal_marked_score_split hg hb K g f]
  have e (z : Duo n 1) :
      linear (together β z) g + railMark K (stitch β z) =
        selfBond β g + (bathAction β (bathBonds g) z.1 + localMark β K z.1) +
          clonePrimalMarkedRow β K (freshRow g) z := by
    rw [score_exact hb hn,mark_adds hb.le hn (by omega : 0<1),clonePrimalMarkedRow]
    unfold localMark
    ring
  simp_rw [e]
  exact normalized_split (μ:=freeLoops n Γ β) (ν₀:=freeLoops 1 Γ β)
    (clone_primal_marked_bath_tame β K (bathBonds g))
    (clone_primal_marked_row_tame β K (freshRow g))
    (pair_tame f (stitch_m β)) (selfBond β g)

end SK
end
end
#print axioms SK.clone_primal_marked_restoration_positive
#print axioms SK.clone_primal_marked_score_split
#print axioms SK.clone_primal_marked_restore_original
