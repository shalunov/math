module
public import SKMatchedResponse
public import SKTilt

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Classical
namespace SK
variable {n : ℕ}

theorem original_valid_tapes_meas (β : ℝ) :
    MeasurableSet {p : History n|valid β 0 p.count p.tape} := by
  have he : {p : History n|valid β 0 p.count p.tape} =
    {p : History n|0 < dyWeight 0 1 β 0 p.start p.count p.tape} := by
    ext p
    change valid β 0 p.count p.tape ↔ 0 < dyWeight 0 1 β 0 p.start p.count p.tape
    constructor
    · intro h
      rw [density_formula _ h]
      positivity
    · intro h
      by_contra hn
      rw [density_support _ hn] at h
      exact (lt_irrefl _ h)
  rw [he]
  apply measurableSet_lt measurable_const
  exact histories fun x k => density_meas 0 1 β x k (z:=id) (r:=fun _=>0)
    measurable_const measurable_id

/-- All jump tapes on the original microscopic Gibbs measure are
    valid; this holds for arbitrary literal diagonal disorder. -/
theorem original_valid_tapes_ae (d : Cube n→ℝ) (Γ β : ℝ) :
    ∀ᵐ p ∂gibbsLoops d Γ β, valid β 0 p.count p.tape := by
  unfold gibbsLoops
  apply Measure.ae_smul_measure
  unfold loopMass fromStart
  rw [Measure.ae_sum_iff]
  intro x
  rw [Measure.ae_sum_iff]
  intro k
  unfold batch
  rw [ae_map_iff (measurable_record x k).aemeasurable (original_valid_tapes_meas β),
    ae_withDensity_iff (closed_meas d Γ β x k)]
  refine Eventually.of_forall fun w hw=>?_
  change valid β 0 k w
  by_contra hn
  apply hw
  unfold closedWeight
  rw [density_support _ hn]
  simp

theorem original_overlap_comm (x y : Cube n) : overlap x y = overlap y x := by
  unfold overlap
  congr 1
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem original_pin_one_coordinate_le {β a b t u : ℝ} (ht : t∈Icc a b) (hu : u∈Icc a b)
    (p : History n) (hp : valid β 0 p.count p.tape) (x : Cube n) :
    |overlap (spinPath p t) x - overlap (spinPath p u) x| ≤
      2 * (Jumps (Ioc a b) p:ℝ)/n := by
  rcases le_total t u with h|h
  · have h0 : |overlap (spinPath p t) x - overlap (spinPath p u) x| ≤
        2*(Jumps (Ioc t u) p:ℝ)/n :=
      tape_change β t u h x hp p.start
    have hJ : (Jumps (Ioc t u) p:ℝ)≤(Jumps (Ioc a b) p:ℝ) :=
      Nat.cast_le.mpr (flips_mono (Ioc_subset_Ioc ht.1 hu.2) p.count p.tape)
    exact h0.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hJ (by norm_num)) (Nat.cast_nonneg _))
  · rw [abs_sub_comm]
    have h0 : |overlap (spinPath p u) x - overlap (spinPath p t) x| ≤
        2*(Jumps (Ioc u t) p:ℝ)/n :=
      tape_change β u t h x hp p.start
    have hJ : (Jumps (Ioc u t) p:ℝ)≤(Jumps (Ioc a b) p:ℝ) :=
      Nat.cast_le.mpr (flips_mono (Ioc_subset_Ioc hu.1 ht.2) p.count p.tape)
    exact h0.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hJ (by norm_num)) (Nat.cast_nonneg _))

/-- Moving both clocks of a genuine microscopic overlap costs only
    the counts on their respective tapes, including one-sided pins
    at either endpoint and the case of the same tape twice. -/
theorem original_pin_pair_le {β a b c e t u s v : ℝ}
    (ht : t∈Icc a b) (hu : u∈Icc a b) (hs : s∈Icc c e) (hv : v∈Icc c e)
    (p r : History n) (hp : valid β 0 p.count p.tape) (hr : valid β 0 r.count r.tape) :
    |overlap (spinPath p t) (spinPath r s)-overlap (spinPath p u) (spinPath r v)| ≤
      2 * (Jumps (Ioc a b) p:ℝ)/n + 2 * (Jumps (Ioc c e) r:ℝ)/n := by
  refine (abs_sub_le _ (overlap (spinPath p u) (spinPath r s)) _).trans (add_le_add
    (original_pin_one_coordinate_le ht hu p hp _) ?_)
  simpa only [original_overlap_comm (spinPath p u) (spinPath r s),
    original_overlap_comm (spinPath p u) (spinPath r v)] using
    (original_pin_one_coordinate_le hs hv r hr (spinPath p u))

end SK
end
end
#print axioms SK.original_valid_tapes_ae
#print axioms SK.original_pin_pair_le
