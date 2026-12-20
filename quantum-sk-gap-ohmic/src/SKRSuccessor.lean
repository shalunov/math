module
public import SKRJoint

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

def railScore (β : ℝ) (g : Sample n) (z : Rail n) := linear (rails β z) g

theorem rail_score_tame (β : ℝ) (g : Sample n) : Tame (railScore β g) :=
  tame_sum (F:=fun i z => rails β z i * g i) fun i =>
    tame_mul ⟨rails_m β i,|β / Real.sqrt (2*n)|,fun z => bounded_coeff β (unrollRail_m z) i⟩
      (tame_const _)

theorem physical_weight_exact (hg : 0 ≤ Γ) (hb : 0 < β) (g : Sample n) :
    gibbsLoops (energy g) Γ β = reweight (freeLoops n Γ β) (Gaction β g) := by
  rw [← clone_marked_zero_exact hg hb]
  simp only [clonePanelMarked,volumeZ,pathWeight,one_mul,markTerm,inner_zero_left,zero_mul,
    add_zero,mul_zero,reweight,expoZ]

theorem score_split (hg : 0 ≤ Γ) (hb : 0 < β) (g : Sample (n+1))
    {F : Rail (n+1) → ℝ} (f : Tame F) :
    (∫ p, F (rail β p) ∂gibbsLoops (energy g) Γ β) =
    (∫ z : Duo n 1, Real.exp (linear (together β z) g)*F (stitch β z) ∂freePair n 1 Γ β) /
      (∫ z : Duo n 1, Real.exp (linear (together β z) g) ∂freePair n 1 Γ β) := by
  have := free_prob hg hb (n+1)
  have u := rail_score_tame β g
  have v : Tame (Gaction β g) :=
    tame_sum (F:=fun i p => clockCoeff β p i * g i) fun i =>
      tame_mul (site_tame β i) (tame_const _)
  have r (L : Rail (n+1) → ℝ) (w : Tame L) :
      (∫ p, L (rail β p) ∂freeLoops (n+1) Γ β) =
        ∫ z : Duo n 1, L (stitch β z) ∂freePair n 1 Γ β := by
    rw [← integral_map (rail_m _).aemeasurable w.1.aestronglyMeasurable,free_block_law hg hb n 1,
      integral_map (stitch_m _).aemeasurable w.1.aestronglyMeasurable]
  rw [physical_weight_exact hg hb,reweight_int v,expoZ]
  have a (p : History (n+1)) : Gaction β g p = railScore β g (rail β p) := by
    rw [railScore,rails_eq hb.le];rfl
  simp_rw [a]
  exact congrArg₂ (· / ·) (r _ (tame_mul (tame_exp u) f)) (r _ (tame_exp u))

-- REPORTS
end SK
end
end
#check SK.rail_score_tame
#print axioms SK.rail_score_tame
#check SK.physical_weight_exact
#print axioms SK.physical_weight_exact
#check SK.score_split
#print axioms SK.score_split
