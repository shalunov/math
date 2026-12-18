module

public import FrozenSectorSplit
public import FrozenShapeScore
public import FrozenGaussShift

@[expose] public section

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Classical Topology
namespace Paper3.FrozenShort
open Paper3.Lap Paper3.Cut Paper3.Thermo Paper3.Interp Paper3.UnfrozenUpper
variable {n : ℕ}

theorem turns_overlap_sourceSign (y : Paper3.Spin n) (w : Paper3.Paths n) (t : ℝ) :
    Paper3.overlap (Paper3.state (turns y w) t) y =
      (∑ i, sourceSign (w i) t)/(n:ℝ) := by
  unfold Paper3.overlap
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change Paper3.Thermo.pm (Paper3.value (turns y w i) t) * Paper3.Thermo.pm (y i) = _
  cases hy : y i
  · have ht : turns y w i=Paper3.Cut.reflect (w i) := by simp [turns,hy]
    rw [ht,flip_value]
    simp [Paper3.Thermo.pm,sourceSign]
  · simp [turns,hy,sourceSign,show Paper3.Thermo.pm true=1 from rfl]

theorem overlapTime_turns_eq (p : ℕ) (L : ℝ) (y : Paper3.Spin n) (w : Paper3.Paths n) :
    Paper3.FrozenFraction.overlapTime p L y (turns y w) = sourceR L p (empiricalLoop w) := by
  unfold Paper3.FrozenFraction.overlapTime sourceR
  simp_rw [turns_overlap_sourceSign,empiricalLoop_integral w (sourceSign_meas _)]
  rfl

theorem cEnergy_turns_eq (p : ℕ) (L : ℝ) (y : Paper3.Spin n) (w : Paper3.Paths n) :
    Paper3.actionCov p L (turns y w) (turns y w)/2 = (n:ℝ) * energyP p L (empiricalLoop w) := by
  rw [Paper3.Thermo.cov_integral,turns_q]
  unfold energyP corr
  simp_rw [empirical_pair]
  ring

theorem crop_sample_constraints (hn : 0<n) (p : ℕ) {L d e : ℝ} (hL : 0<L)
    (hd : d≤1/2) (w : Paper3.Paths n) :
    w ∈ Paper3.OpenGlue.warmFeatureCrop p L d e ↔
      (∫ ω,moving ω ∂empiricalLoop w)≤d ∧
        L^2-4*energyP p L (empiricalLoop w)≤L^2*e := by
  letI : NeZero n := ⟨hn.ne'⟩
  rw [crop_is_empirical hn p hL hd]
  simp_rw [pass5_moving]
  change (actProb (empiricalLoop w)≤d ∧ warmDefect L p (empiricalLoop w)≤L^2*e) ↔
    actProb (empiricalLoop w)≤d ∧ L^2-4*energyP p L (empiricalLoop w)≤L^2*e
  refine and_congr_right (fun h => ?_)
  rw [warmDefect_physical hL p _ (h.trans hd)]
  unfold energyP corr
  have he : 4*((∫ z, (∫ ω, Paper3.Thermo.pair ω z ∂empiricalLoop w)^p ∂Paper3.Thermo.area L)/4) =
      ∫ z, (∫ ω, Paper3.Thermo.pair ω z ∂empiricalLoop w)^p ∂Paper3.Thermo.area L := by ring
  rw [he]

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.overlapTime_turns_eq
#print axioms Paper3.FrozenShort.cEnergy_turns_eq
#print axioms Paper3.FrozenShort.crop_sample_constraints
