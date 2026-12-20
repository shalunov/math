module
public import SKConditionalWick

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}
variable {V : History n → ℝ} {ι : Type} [Fintype ι]

def markedBath (Γ β : ℝ) (X : Kern) (V : History n → ℝ) (g : Sample n) :=
  reweight (cavityBath Γ β X g) V

theorem marked_bath_prob (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (v : Tame V) (g : Sample n) : IsProbabilityMeasure (markedBath Γ β X V g) := by
  have := cavity_prob hg hb X g
  exact reweight_prob _ v

theorem condition_rows (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (X : Kern) (v : Tame V) {d : Duo n 1 → ℝ} (m : Tame d)
    {G : ι → Duo n 1 → ℝ} (w : ∀ i, Tame (G i)) :
    let L := fun g => wickValue ((markedBath Γ β X V g).prod (freeLoops 1 Γ β)) d G
    Integrable L (disorder n) ∧ sameLog Γ β X V d G = ∫ g, L g ∂disorder n := by
  have := pair_prob hg hb n 1
  have := free_prob hg hb 1
  have := free_prob hg hb n
  let b := fun z : Duo n 1 => tiltedBase β X V z.1
  have bh : Tame b := pair_tame (tiltedBase_tame v β X) measurable_fst
  have j := conditional_wick (μ:=freePair n 1 Γ β) bh (live_tame β) m w
  have e (g : Sample n) :
      wickValue ((markedBath Γ β X V g).prod (freeLoops 1 Γ β)) d G =
      wickValue (liveRef (freePair n 1 Γ β) b (livePart β) g) d G := by
    have := marked_bath_prob hg hb X v g
    apply integral_congr_ae
    filter_upwards with h
    unfold gLog
    apply congrArg Real.log
    have u := score_tame m w 1 (renorm 1) h
    have t := score_tame (tiltedBase_tame v β X) (scaled_tame β) 1 (renorm 1) g
    have q := (reweight_lift (freeLoops n Γ β) (freeLoops 1 Γ β) t u).trans
      (live_integral hg hb hn X v _ _)
    exact (integral_prod _ (tame_int (tame_exp u))).trans q.symm
  dsimp only
  rw [← same_log hg hb hn X v m w,funext e]
  exact j

theorem denominator_nonpos (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (X : Kern) (v : Tame V) :
    sameLog Γ β X V (fun _ => 0) (missingPart β) ≤ 0 := by
  rw [(condition_rows hg hb hn X v (tame_const 0) (restore_tame β)).2]
  apply integral_nonpos
  intro g
  have := free_prob hg hb 1
  have := marked_bath_prob hg hb X v g
  exact wick_nonpos (restore_tame β)

theorem denominator_mean (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (v : Tame V) (g : Sample n) :
    (∫ z, rowMass ((markedBath Γ β X V g).prod (freeLoops 1 Γ β))
      (missingPart β) z ∂white (Bond n)) = 1 := by
  have := free_prob hg hb 1
  have := marked_bath_prob hg hb X v g
  exact (row_mass_mean (restore_tame β)).2

-- REPORTS
end SK
end
end
#check SK.marked_bath_prob
#print axioms SK.marked_bath_prob
#check SK.condition_rows
#print axioms SK.condition_rows
#check SK.denominator_nonpos
#print axioms SK.denominator_nonpos
#check SK.denominator_mean
#print axioms SK.denominator_mean
