import RR.Cost
open Filter
open scoped Topology
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open Set MeasureTheory RR.Enum RR.Transport RR.Cube RR.Laws
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor rawXor_translate_cont)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.FiniteHead
open scoped Classical ENNReal
namespace RR.Extract
noncomputable section

variable {k : Tape → ℕ → ℕ}

theorem start (a : Point) (k : Tape → ℕ → ℕ) (m : ℕ) :
    price (cuts a) k m 0 ≤ width m := by
  have e : viewAt k 0 = split := by
    funext v
    apply Prod.ext rfl
    funext i
    simp [viewAt,Separation.overwrite]
  unfold price paid
  rw [e,split_measurePreserving.measureReal_preimage
    (Universal.joint_open _ _).measurableSet.nullMeasurableSet]
  have g := ENNReal.toReal_mono (by unfold fairTestBudget;finiteness)
    (Universal.joint_mass a m)
  apply g.trans
  rw [fairTestBudget,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,
    width,inv_pow,← one_div]
  exact one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^m)
    (pow_le_pow_right₀ (by norm_num) m.le_succ)

theorem initial (a : Point) (h : Measurable k) (l : ℕ) :
    price (cuts a) k (2*l) l ≤ width l := by
  have y (n : ℕ) : price (cuts a) k (2*l) n ≤ 2^n * width (2*l) := by
    induction n with
    | zero => simpa using start a k (2*l)
    | succ n ih =>
      apply (early _ h _ _).trans
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by norm_num)
  apply (y l).trans
  rw [width,width,two_mul,pow_add]
  exact le_of_eq (by field_simp)

theorem late (a : Point) (h : Measurable k) (s : Small (cuts a) k) (l n : ℕ) (x : l ≤ n) :
    price (cuts a) k (2*l) n ≤ 2 * width l := by
  have w : 0 ≤ width n := by unfold width; positivity
  apply le_trans (le_add_of_nonneg_right w)
  clear w
  induction n, x using Nat.le_induction with
  | base => linarith [initial a h l]
  | succ n h' ih => exact (step h s (by omega)).trans ih

theorem approaches (k : Tape → ℕ → ℕ) (v : Tape) :
    Tendsto (fun n => viewAt k n v) atTop (𝓝 ((split v).1,tape k (split v).1)) := by
  apply tendsto_const_nhds.prodMk_nhds
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n l
  exact (ite_eq_left l).symm

def miss (A : Record) (k : Tape → ℕ → ℕ) (m : ℕ) :=
  {r | (r,tape k r) ∈ Universal.joint A m}

theorem final_bound (a : Point) (h : Measurable k) (s : Small (cuts a) k) (l : ℕ) :
    fairHaar.real (miss (cuts a) k (2*l)) ≤ 2 * width l := by
  let B (j : ℕ) := {v | ∀ n ≥ j, v ∈ paid (cuts a) k (2*l) n}
  have u : Monotone B := fun _ _ p _ q n w => q n (p.trans w)
  have b : (fun v => (split v).1) ⁻¹' miss (cuts a) k (2*l) ⊆ ⋃ j, B j := by
    intro v hv
    have t := (approaches k v).eventually ((Universal.joint_open _ _).mem_nhds
      (show ((split v).1,tape k (split v).1) ∈ Universal.joint (cuts a) (2*l) from hv))
    exact Set.mem_iUnion.mpr (eventually_atTop.mp t)
  have e : MeasurableSet (miss (cuts a) k (2*l)) :=
    (Universal.joint_open _ _).measurableSet.preimage (measurable_id.prodMk (tape_meas h))
  have p : MeasurePreserving (fun v => (split v).1) fairHaar fairHaar :=
    (show MeasurePreserving Prod.fst (fairHaar.prod fairHaar) fairHaar from
      ⟨measurable_fst,by rw [Measure.map_fst_prod];simp⟩).comp split_measurePreserving
  rw [← p.measureReal_preimage e.nullMeasurableSet]
  apply (measureReal_mono b).trans
  apply le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop (μ:=fairHaar) u))
  filter_upwards [eventually_ge_atTop l] with n hn
  exact (measureReal_mono (show B n ⊆ paid (cuts a) k (2*l) n from
    fun _ e => e n le_rfl)).trans (late a h s l n hn)

theorem avoids (a : Point) (h : Measurable k) (s : Small (cuts a) k) :
    ∀ᵐ r ∂fairHaar, ∃ m, (r,tape k r) ∉ Universal.joint (cuts a) m := by
  rw [ae_iff]
  apply (measureReal_eq_zero_iff (by finiteness)).mp
  apply le_antisymm _ measureReal_nonneg
  have u : Tendsto width atTop (𝓝 0) := by
    unfold width
    simp only [one_div,← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have t := u.const_mul 2
  rw [mul_zero] at t
  apply ge_of_tendsto t
  apply Eventually.of_forall
  intro l
  apply le_trans _ (final_bound a h s l)
  refine measureReal_mono ?_
  intro r hr
  exact by_contra fun y => hr ⟨2*l,y⟩

end
end RR.Extract
