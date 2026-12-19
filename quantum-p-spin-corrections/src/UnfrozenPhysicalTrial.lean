module

public import UnfrozenHelper
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Paper3.UnfrozenLower

open UnfrozenTwoFlip

def time (L : ℝ) : Measure ℝ := volume.restrict (Icc 0 L)
instance (L : ℝ) : IsFiniteMeasure (time L) := by
  unfold time; infer_instance

def h (L : ℝ) (w : Loop) : ℝ := minority L w.1 w
def weight (p L : ℝ) (w : Loop) : ℝ :=
  if w.2.1 ≤ 1 then Real.exp (-(p*L) * h L w) else 0
def active (w : Loop) : ℝ := if w.2.1 = 0 then 0 else 1
def normFactor (p L G : ℝ) : ℝ := 1 + activeMass p L G
def dens (p L G : ℝ) (w : Loop) : ℝ := weight p L w / normFactor p L G

theorem time_mass {L : ℝ} (hL : 0 ≤ L) : (time L).real univ = L := by
  simp [time,Measure.real,Real.volume_Icc,hL]

theorem h_meas (L : ℝ) : Measurable (h L) := by
  have hm : Measurable (fun z : Loop × ℝ => if value z.1 z.2 = z.1.1 then (0:ℝ) else 1) :=
    Measurable.ite (measurableSet_eq_fun measurable_value measurable_fst.fst)
      measurable_const measurable_const
  have hu : Measurable (fun w : Loop => away L w.1 w) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν:=time L)).measurable
  exact hu.min (measurable_const.sub hu)

theorem h_bounds {L : ℝ} (hL : 0 ≤ L) (w : Loop) : 0 ≤ h L w ∧ h L w ≤ L := by
  have hm : Measurable (fun t : ℝ => if value w t = w.1 then (0:ℝ) else 1) :=
    Measurable.ite (measurableSet_eq_fun
      (measurable_value.comp (f := fun t : ℝ => (w, t)) (measurable_const.prodMk measurable_id)) measurable_const)
      measurable_const measurable_const
  have hb : ∀ t : ℝ, ‖(if value w t = w.1 then (0:ℝ) else 1)‖ ≤ 1 := by
    intro t; split <;> simp
  have hi : Integrable (fun t : ℝ => if value w t = w.1 then (0:ℝ) else 1) (time L) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)
  have h0 : 0 ≤ away L w.1 w := integral_nonneg fun _ => by split <;> norm_num
  have h1 : away L w.1 w ≤ L := by
    change (∫ t, (if value w t = w.1 then (0:ℝ) else 1) ∂time L) ≤ L
    have hx := integral_mono hi (integrable_const (1:ℝ)) (f:=fun t => if value w t = w.1 then (0:ℝ) else 1)
      (by intro t; dsimp; split <;> norm_num)
    simpa only [integral_const,smul_eq_mul,mul_one,time_mass hL] using hx
  exact ⟨le_min h0 (sub_nonneg.mpr h1), (min_le_left _ _).trans h1⟩

theorem weight_meas (p L : ℝ) : Measurable (weight p L) := by
  exact Measurable.ite (measurableSet_le measurable_snd.fst measurable_const)
    ((measurable_const.mul (h_meas L)).exp) measurable_const

theorem active_meas : Measurable active := by
  exact Measurable.ite (measurableSet_eq_fun measurable_snd.fst measurable_const)
    measurable_const measurable_const

theorem weight_bounds {p L : ℝ} (hp : 0 ≤ p) (hL : 0 ≤ L) (w : Loop) :
    0 ≤ weight p L w ∧ weight p L w ≤ 1 := by
  unfold weight
  split
  · exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hp hL) |> fun hh => mul_nonpos_of_nonpos_of_nonneg hh (h_bounds hL w).1)⟩
  · norm_num

theorem static_h {L : ℝ} (hL : 0 ≤ L) (u : Fin (2*0) → ℝ) (b : Bool) :
    h L (encode 0 b u) = 0 := by
  have hv (t : ℝ) : value (encode 0 b u) t = b := by simp [value,encode]
  have hz : (encode 0 b u).1 = b := rfl
  simp [h,minority,away,hz,hv,hL]

/-- Integrating on the ACTUAL bare loop measure counts the two signs of each sector. -/
theorem integral_sectors {L G C : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G)
    (f : Loop → ℝ) (hf : Measurable f) (hb : ∀ w, ‖f w‖ ≤ C)
    (hs : ∀ w, 1 < w.2.1 → f w = 0) :
    (∫ w, f w ∂bare L G) =
      (1/2:ℝ) * ((∫ u, f (encode 0 false u) ∂cube L 0) +
        (∫ u, f (encode 0 true u) ∂cube L 0)) +
      (G^2/4) * ((∫ u, f (encode 1 false u) ∂cube L 1) +
        (∫ u, f (encode 1 true u) ∂cube L 1)) := by
  have : IsFiniteMeasure (bare L G) := ⟨by rw [bare_mass hL hG]; exact ENNReal.ofReal_lt_top⟩
  have hi : Integrable f (bare L G) := Integrable.of_bound hf.aestronglyMeasurable C (.of_forall hb)
  have term (k : ℕ) (b : Bool) :
      (∫ w, f w ∂(cube L k).map (encode k b)) = ∫ u, f (encode k b u) ∂cube L k :=
    integral_map (encode_meas _ _).aemeasurable hf.aestronglyMeasurable
  have im (k : ℕ) (b : Bool) : Integrable f ((cube L k).map (encode k b)) := by
    have : IsFiniteMeasure (cube L k) := ⟨by rw [cube_mass hL]; exact ENNReal.ofReal_lt_top⟩
    have : IsFiniteMeasure ((cube L k).map (encode k b)) := (cube L k).isFiniteMeasure_map _
    exact Integrable.of_bound hf.aestronglyMeasurable C (.of_forall hb)
  unfold bare at hi ⊢
  rw [integral_sum_measure hi]
  have cnonneg (k : ℕ) : 0 ≤ G^(2*k)/(Nat.factorial (2*k):ℝ)/2 := by positivity
  simp_rw [integral_smul_measure, integral_add_measure (im _ false) (im _ true), term,
    smul_eq_mul, ENNReal.toReal_ofReal (cnonneg _)]
  rw [tsum_eq_sum (s:=Finset.range 2)]
  · norm_num [Finset.sum_range_succ,div_eq_mul_inv] 
    left
    ring
  · intro k hk
    have hh (b : Bool) (u : Fin (2*k) → ℝ) : f (encode k b u) = 0 :=
      hs _ (by simp only [encode]; simpa using hk)
    simp_rw [hh,integral_zero,add_zero,mul_zero]

theorem normalizer {p L G : ℝ} (hp : 0 < p) (hL : 0 < L) (hG : 0 ≤ G) :
    (∫ w, weight p L w ∂bare L G) = normFactor p L G := by
  rw [integral_sectors (C:=1) hL.le hG _ (weight_meas p L)
    (fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (weight_bounds hp.le hL.le w).1]
                 exact (weight_bounds hp.le hL.le w).2)
    (fun w hw => if_neg (not_le.mpr hw))]
  have he (b : Bool) (u : Fin (2*0) → ℝ) : weight p L (encode 0 b u) = 1 := by
    rw [weight, if_pos (show (encode 0 b u).2.1 ≤ 1 from Nat.zero_le _), static_h hL.le u b, mul_zero, Real.exp_zero]
  have h1 (b : Bool) (u : Fin (2*1) → ℝ) : weight p L (encode 1 b u) =
      Real.exp (-(p*L)*minority L b (encode 1 b u)) := by simp [weight,h,encode]
  simp_rw [he,h1,integral_const,smul_eq_mul,mul_one,Measure.real,cube_mass hL.le,
    Nat.mul_zero,pow_zero,ENNReal.ofReal_one,ENNReal.toReal_one]
  unfold normFactor
  linarith [staticTwo_clock_sum hp hL G]

theorem active_numerator {p L G : ℝ} (hp : 0 < p) (hL : 0 < L) (hG : 0 ≤ G) :
    (∫ w, weight p L w * active w ∂bare L G) = activeMass p L G := by
  rw [integral_sectors (C:=1) hL.le hG (fun w => weight p L w * active w) ((weight_meas p L).mul active_meas)
    (fun w => by
      have hw := weight_bounds hp.le hL.le w
      unfold active
      split <;> simp [Real.norm_eq_abs,abs_of_nonneg hw.1,hw.2])
    (fun w hw => by simp [weight, not_le.mpr hw])]
  have e0 (b : Bool) (u : Fin (2*0) → ℝ) : active (encode 0 b u) = 0 := rfl
  have e1 (b : Bool) (u : Fin (2*1) → ℝ) : weight p L (encode 1 b u) * active (encode 1 b u) =
      Real.exp (-(p*L)*minority L b (encode 1 b u)) := by simp [weight,active,h,encode]
  simp_rw [e0,mul_zero,e1,integral_zero,add_zero,mul_zero,zero_add]
  linarith [staticTwo_clock_sum hp hL G]

theorem normFactor_pos {p L G : ℝ} (hp : 0 < p) : 0 < normFactor p L G := by
  unfold normFactor; linarith [(activeMass_bounds (L:=L) hp G).1]

theorem dens_integral {p L G : ℝ} (hp : 0 < p) (hL : 0 < L) (hG : 0 ≤ G) :
    (∫ w, dens p L G w ∂bare L G) = 1 := by
  simp_rw [dens,div_eq_mul_inv,integral_mul_const,normalizer hp hL hG]
  exact mul_inv_cancel₀ (normFactor_pos hp).ne'

theorem activity_integral {p L G : ℝ} (hp : 0 < p) (hL : 0 < L) (hG : 0 ≤ G) :
    (∫ w, dens p L G w * active w ∂bare L G) = activeMass p L G / normFactor p L G := by
  simp_rw [dens,div_eq_mul_inv,mul_right_comm (weight p L _) (normFactor p L G)⁻¹,
    integral_mul_const,active_numerator hp hL hG]

#print axioms integral_sectors
#print axioms normalizer
#print axioms active_numerator
#print axioms dens_integral
#print axioms activity_integral
end Paper3.UnfrozenLower
