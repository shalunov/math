module
public import SKReplicaGram

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

theorem pairing_error (u X Y : Kern) (h : ‖X-Y‖^2 ≤ ε^2) (p : 0 < ε) :
    |inner ℝ u X - inner ℝ u Y| ≤ ‖u‖*ε := by
  rw [← inner_sub_right]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
    (by nlinarith [norm_nonneg (X-Y)]) (norm_nonneg _))

theorem finite_endpoint (hb : 0 < β) (z : Replicas n) (p : 0 < ε)
    (f : ‖D-Qblock β z.1‖^2 ≤ ε^2) (g : ‖D-Qblock β z.2‖^2 ≤ ε^2)
    (v : nonstaticSq β z ≤ ε^2) (u : ClockVector) :
    |staticCoord β z| * inner ℝ (clockRank u u) (probeMark hb 0) ≤
      inner ℝ (clockRank u u) D + 2*‖clockRank u u‖*ε := by
  have a := (abs_le.mp (pairing_error (clockRank u u) D _ f p)).1
  have b := (abs_le.mp (pairing_error (clockRank u u) D _ g p)).1
  rw [← static_norm hb] at v
  have r := pairing_error (clockRank u u) _ _ v p
  have i := (abs_abs_sub_abs_le _ _).trans r
  rw [real_inner_smul_right,abs_mul,abs_of_nonneg (show
    0 ≤ inner ℝ (clockRank u u) (probeMark hb 0) by
      rw [static_projector];exact mul_self_nonneg _)] at i
  linarith [(abs_le.mp i).1,rank_gram β z.1 z.2 u]

def scalarEvent (β q : ℝ) (n : ℕ) := {z : Replicas n | q ≤ |staticCoord β z|}

theorem scalar_exclusion (hb : 0 < β) (d : positiveClock D) {q : ℝ}
    (l : ¬ positiveClock (D-q • probeMark hb 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n, scalarEvent β q n ⊆ nonstaticEvent β ε n ∪
      (farBath β ε D n ×ˢ Set.univ ∪ Set.univ ×ˢ farBath β ε D n) := by
  have j : ¬ ∀ u : ClockVector, 0 ≤ inner ℝ (clockRank u u) (D-q • probeMark hb 0) := by
    intro a
    refine l ⟨fun u v => ?_,a⟩
    rw [inner_sub_right,inner_sub_right,d.1,real_inner_smul_right,
      real_inner_smul_right,static_projector,static_projector,mul_comm (∫ t, u t ∂clock)]
  obtain ⟨u,a⟩ := not_forall.mp j
  rw [inner_sub_right,real_inner_smul_right,not_le,sub_neg] at a
  let A := q*inner ℝ (clockRank u u) (probeMark hb 0) - inner ℝ (clockRank u u) D
  have m : 0 < A := sub_pos.mpr a
  let ε := A/(2*‖clockRank u u‖+1)
  have p : 0 < ε := by unfold ε;positivity
  have t : ε*(2*‖clockRank u u‖+1) = A := div_mul_cancel₀ _ (by positivity)
  refine ⟨ε,p,fun n z hz => ?_⟩
  change q ≤ |staticCoord β z| at hz
  by_contra h
  have v : nonstaticSq β z ≤ ε^2 := le_of_not_gt (fun e => h (Or.inl e))
  have f : ‖D-Qblock β z.1‖^2 ≤ ε^2 :=
    le_of_not_gt (fun e => h (Or.inr (Or.inl ⟨e,trivial⟩)))
  have g : ‖D-Qblock β z.2‖^2 ≤ ε^2 :=
    le_of_not_gt (fun e => h (Or.inr (Or.inr ⟨trivial,e⟩)))
  have i := (mul_le_mul_of_nonneg_right hz (show 0 ≤ inner ℝ (clockRank u u) (probeMark hb 0)
    by rw [static_projector]; exact mul_self_nonneg _)).trans (finite_endpoint hb z p f g v u)
  unfold A at t
  linarith

-- REPORTS
end SK
end
end
#check SK.pairing_error
#print axioms SK.pairing_error
#check SK.finite_endpoint
#print axioms SK.finite_endpoint
#check SK.scalar_exclusion
#print axioms SK.scalar_exclusion
