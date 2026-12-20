module
public import SKRNormalizer

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

def deletedGibbs (Γ β : ℝ) (J : Sample n) :=
  reweight (freeLoops n Γ β) (bathAction β J)

def restoreMass (Γ β : ℝ) (g : Fin n → ℝ) :=
  rawSite (freeLoops 1 Γ β) (rowAction β g)

def restoreSite (Γ β : ℝ) (g : Fin n → ℝ) (p : History n) :=
  reweight (freeLoops 1 Γ β) (fun t => rowAction β g (p,t))

def physicalRatio (Γ β : ℝ) (J : Sample n) (g : Fin n → ℝ) (F : Rail (n+1) → ℝ) :=
  (∫ p, restoreMass Γ β g p * (∫ t, F (stitch β (p,t)) ∂restoreSite Γ β g p) ∂deletedGibbs Γ β J) /
    (∫ p, restoreMass Γ β g p ∂deletedGibbs Γ β J)

theorem restore_positive (hg : 0 ≤ Γ) (hb : 0 < β) (J : Sample n) (g : Fin n → ℝ) :
    IsProbabilityMeasure (deletedGibbs Γ β J) ∧
    (∀ p, IsProbabilityMeasure (restoreSite Γ β g p) ∧ 0 < restoreMass Γ β g p) ∧
    0 < ∫ p, restoreMass Γ β g p ∂deletedGibbs Γ β J := by
  have := free_prob hg hb n
  have := free_prob hg hb 1
  have b := bath_action_tame β J
  have r := row_action_tame β g
  exact ⟨reweight_prob _ b,fun p => ⟨reweight_prob _ (tame_row r p),expo_pos (tame_row r p)⟩,
    site_denominator_positive b r⟩

theorem restore_original (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (g : Sample (n+1))
    {F : Rail (n+1) → ℝ} (f : Tame F) :
    (∫ p, F (rail β p) ∂gibbsLoops (energy g) Γ β) =
      physicalRatio Γ β (bathBonds g) (freshRow g) F := by
  have := free_prob hg hb n
  have := free_prob hg hb 1
  rw [score_split hg hb g f]
  simp_rw [score_exact hb hn]
  exact normalized_split (μ:=freeLoops n Γ β) (ν₀:=freeLoops 1 Γ β)
    (bath_action_tame β (bathBonds g)) (row_action_tame β (freshRow g))
    (pair_tame f (stitch_m β)) (selfBond β g)

-- REPORTS
end SK
end
end
#check SK.restore_positive
#print axioms SK.restore_positive
#check SK.restore_original
#print axioms SK.restore_original
