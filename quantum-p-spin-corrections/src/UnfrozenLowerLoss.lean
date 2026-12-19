module

public import UnfrozenTrialEntropy

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Paper3.UnfrozenLower
open UnfrozenTwoFlip

def bit (w : Loop) (t : ℝ) : ℝ := if value w t = w.1 then 0 else 1
def disagree (w : Loop) (z : ℝ × ℝ) : ℝ := if value w z.1 = value w z.2 then 0 else 1
def area (L : ℝ) : Measure (ℝ × ℝ) := (time L).prod (time L)

instance (L : ℝ) : IsFiniteMeasure (area L) := by unfold area; infer_instance

theorem bit_meas (w : Loop) : Measurable (bit w) :=
  Measurable.ite (measurableSet_eq_fun
    (measurable_value.comp (f := fun t : ℝ => (w, t)) (measurable_const.prodMk measurable_id)) measurable_const)
    measurable_const measurable_const

theorem disagree_meas : Measurable (Function.uncurry disagree) :=
  Measurable.ite (measurableSet_eq_fun
    (measurable_value.comp (f := fun z : Paper3.Loop × ℝ × ℝ => (z.1, z.2.1)) (measurable_fst.prodMk measurable_snd.fst))
    (measurable_value.comp (f := fun z : Paper3.Loop × ℝ × ℝ => (z.1, z.2.2)) (measurable_fst.prodMk measurable_snd.snd)))
      measurable_const measurable_const

theorem disagree_point (w : Loop) (s t : ℝ) :
    disagree w (s,t) = bit w s * (1-bit w t) + (1-bit w s) * bit w t := by
  unfold disagree bit
  cases w.1 <;> cases value w s <;> cases value w t <;> norm_num

theorem disagreement_identity {L : ℝ} (hL : 0 ≤ L) (w : Loop) :
    (∫ z, disagree w z ∂area L) = 2 * (h L w * (L-h L w)) := by
  have hbi : Integrable (bit w) (time L) := Integrable.of_bound (bit_meas w).aestronglyMeasurable 1
    (.of_forall fun t => by unfold bit; split <;> norm_num)
  have hc : Integrable (fun t => 1-bit w t) (time L) := (integrable_const (1:ℝ)).sub hbi
  have hm : (∫ t, (1-bit w t) ∂time L) = L - away L w.1 w := by
    rw [integral_sub (integrable_const _) hbi, integral_const,smul_eq_mul,mul_one,time_mass hL]
    rfl
  have he (z : ℝ × ℝ) := disagree_point w z.1 z.2
  simp_rw [he]
  unfold area
  rw [integral_add (hbi.mul_prod hc) (hc.mul_prod hbi),
    integral_prod_mul (bit w) (fun t => 1-bit w t),
    integral_prod_mul (fun t => 1-bit w t) (bit w), hm]
  unfold h minority
  change away L w.1 w * (L-away L w.1 w) + (L-away L w.1 w) * away L w.1 w = _
  rcases le_total (away L w.1 w) (L-away L w.1 w) with hw | hw
  · rw [min_eq_left hw]; ring
  · rw [min_eq_right hw]; ring

variable (p L G : ℝ)

def probD (z : ℝ × ℝ) : ℝ := ∫ w, dens p L G w * disagree w z ∂bare L G

theorem dis_bounds {p L G : ℝ} (hp : 0 < p) (hL : 0 < L) (hG : 0 ≤ G) (z : ℝ × ℝ) :
    0 ≤ probD p L G z ∧ probD p L G z ≤ 1 := by
  have : IsFiniteMeasure (bare L G) := ⟨by rw [bare_mass hL.le hG]; exact ENNReal.ofReal_lt_top⟩
  have hi : Integrable (fun w => dens p L G w * disagree w z) (bare L G) := by
    apply Integrable.of_bound ((dens_meas _ _ _).mul
      (disagree_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable 1
    apply Eventually.of_forall
    intro w
    change ‖dens p L G w * disagree w z‖ ≤ 1
    have hb := dens_bounds (G:=G) hp hL.le w
    unfold disagree; split <;> simp [Real.norm_eq_abs,abs_of_nonneg hb.1,hb.2]
  refine ⟨integral_nonneg (fun w => mul_nonneg (dens_bounds (G:=G) hp hL.le w).1
    (by unfold disagree; split <;> norm_num)),?_⟩
  rw [← dens_integral hp hL hG]
  exact integral_mono hi (integrable_dens hp hL.le hG) fun w => by
    change dens p L G w * disagree w z ≤ dens p L G w
    unfold disagree; split <;> simp [(dens_bounds (G:=G) hp hL.le w).1]

theorem probD_meas (L p G : ℝ) (hL : 0 ≤ L) (hG : 0 ≤ G) :
    Measurable (probD p L G) := by
  have : IsFiniteMeasure (bare L G) := ⟨by rw [bare_mass hL hG]; exact ENNReal.ofReal_lt_top⟩
  have hh : Measurable (fun zw : (ℝ × ℝ) × Loop => dens p L G zw.2 * disagree zw.2 zw.1) :=
    ((dens_meas p L G).comp measurable_snd).mul (disagree_meas.comp (f := fun z : (ℝ × ℝ) × Loop => (z.2, z.1))
      (measurable_snd.prodMk measurable_fst))
  exact (hh.stronglyMeasurable.integral_prod_right' (ν:=bare L G)).measurable

theorem total_agreement_loss {p L G : ℝ} (hp : 0 < p) (hL : 0 < L) (hG : 0 ≤ G) :
    (∫ z, probD p L G z ∂area L) ≤ 2*L * (∫ w, dens p L G w * h L w ∂bare L G) := by
  have : IsFiniteMeasure (bare L G) := ⟨by rw [bare_mass hL.le hG]; exact ENNReal.ofReal_lt_top⟩
  let f := fun wz : Loop × (ℝ × ℝ) => dens p L G wz.1 * disagree wz.1 wz.2
  have hf : Integrable f ((bare L G).prod (area L)) := by
    apply Integrable.of_bound (((dens_meas _ _ _).comp measurable_fst).mul disagree_meas).aestronglyMeasurable 1
    apply Eventually.of_forall
    intro w
    have hb := dens_bounds (G:=G) hp hL.le w.1
    change ‖dens p L G w.1 * disagree w.1 w.2‖ ≤ 1
    unfold disagree
    split <;> simp [Real.norm_eq_abs,abs_of_nonneg hb.1,hb.2]
  have hh : (∫ z, probD p L G z ∂area L) = ∫ w, ∫ z, f (w,z) ∂area L ∂bare L G := by
    unfold probD
    exact (integral_integral_swap (f:=fun w z => f (w,z)) hf).symm
  rw [hh]
  simp_rw [f, integral_const_mul, disagreement_identity hL.le, ← integral_const_mul]
  have hi : Integrable (fun w => dens p L G w * (2 * (h L w * (L-h L w)))) (bare L G) := by
    apply Integrable.of_bound ((dens_meas _ _ _).mul (measurable_const.mul
      ((h_meas _).mul (measurable_const.sub (h_meas _))))).aestronglyMeasurable (2*L^2)
    refine .of_forall fun w => ?_
    have hb := h_bounds hL.le w
    have hd := dens_bounds (G:=G) hp hL.le w
    have hn : 0 ≤ L-h L w := sub_nonneg.mpr hb.2
    change ‖dens p L G w * (2 * (h L w * (L-h L w)))‖ ≤ 2*L^2
    have hh : 0 ≤ 2 * (h L w * (L-h L w)) := mul_nonneg (by norm_num) (mul_nonneg hb.1 hn)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hd.1 hh)]
    calc
      _ ≤ 2 * (h L w * (L-h L w)) := mul_le_of_le_one_left hh hd.2
      _ ≤ 2*L^2 := by
        have haux := mul_le_mul hb.2 (sub_le_self L hb.1) hn hL.le
        nlinarith
  refine integral_mono hi ((integrable_dens_h hp hL.le hG).const_mul _) ?_
  intro w
  change dens p L G w * (2 * (h L w * (L-h L w))) ≤ 2*L * (dens p L G w * h L w)
  have hb := h_bounds hL.le w
  have hd := dens_bounds (G:=G) hp hL.le w
  calc
    _ ≤ dens p L G w * (2 * (h L w * L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self L hb.1) hb.1) (by norm_num)) hd.1
    _ = _ := by ring


theorem loss_point (p : ℕ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    1-(1-2*d)^p ≤ 2*p*d := by
  have hq : |1-2*d| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  induction p with
  | zero => simp
  | succ p ih =>
    have hp : (1-2*d)^p ≤ 1 := (le_abs_self _).trans
      (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hq)
    rw [Nat.cast_succ,pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ 2*d by positivity)]

def cost (p : ℕ) (L G : ℝ) : ℝ :=
  (∫ z, (1-(1-2*probD p L G z)^p) ∂area L) / 4

theorem cost_le {p : ℕ} (hp : 0 < p) {L G : ℝ} (hL : 0 < L) (hG : 0 ≤ G) :
    cost p L G ≤ (p:ℝ)*L * (∫ w, dens p L G w * h L w ∂bare L G) := by
  have hr : 0 < (p:ℝ) := by exact_mod_cast hp
  have hb := dis_bounds hr hL hG
  have hm := probD_meas L (p:ℝ) G hL.le hG
  have hi : Integrable (probD p L G) (area L) := Integrable.of_bound hm.aestronglyMeasurable 1
    (.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hb z).1]; exact (hb z).2)
  have hk : Integrable (fun z => 1-(1-2*probD p L G z)^p) (area L) := by
    apply Integrable.of_bound (measurable_const.sub ((measurable_const.sub (measurable_const.mul hm)).pow_const p)).aestronglyMeasurable 2
    refine .of_forall fun z => ?_
    change ‖1-(1-2*probD p L G z)^p‖ ≤ 2
    rw [Real.norm_eq_abs]
    have h0 : |1-2*probD p L G z| ≤ 1 := abs_le.mpr ⟨by linarith [(hb z).2],by linarith [(hb z).1]⟩
    have hh : |(1-2*probD p L G z)^p| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h0
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hh).2],by linarith [(abs_le.mp hh).1]⟩
  have hv := integral_mono hk (hi.const_mul (2*(p:ℝ))) (fun z => by
    simpa only [mul_assoc] using loss_point p (hb z).1 (hb z).2)
  rw [integral_const_mul] at hv
  unfold cost
  linarith [mul_le_mul_of_nonneg_left (total_agreement_loss hr hL hG) (show 0 ≤ 2*(p:ℝ) by positivity)]

/-- The explicit trial is admissible under strict slack and achieves the lower correction. -/
theorem normalized_trial {p : ℕ} (hp : 0 < p) {L G cutoff : ℝ}
    (hL : 0 < L) (hG : 0 ≤ G) (hcut : G^2/p < cutoff) :
    (∫ w, dens p L G w * active w ∂bare L G) < cutoff ∧
    Real.log (normFactor p L G) ≤
      -(∫ w, dens p L G w * Real.log (dens p L G w) ∂bare L G) - cost p L G := by
  have hr : 0 < (p:ℝ) := by exact_mod_cast hp
  constructor
  · rw [activity_integral hr hL hG]
    exact (trial_active_fraction (L:=L) hr G).trans_lt hcut
  · rw [← entropy_exact hr hL hG]
    exact sub_le_sub_left (cost_le hp hL hG) _

/-- The remaining quenched transfer is explicitly the outer (volume-first) input. -/
theorem strict_unfrozen_lower {L G : ℝ} (hL : 0 < L) (hG : 0 ≤ G)
    (Φ cutoff : ℕ → ℝ) (hcut : ∀ᶠ p : ℕ in atTop, G^2/p < cutoff p)
    (lowerTransfer : ∀ᶠ p : ℕ in atTop,
      (∫ w, dens p L G w * active w ∂bare L G) < cutoff p →
      L^2/4 -(∫ w, dens p L G w * Real.log (dens p L G w) ∂bare L G)
        - cost p L G ≤ Φ p) :
    ∀ ε > (0:ℝ), ∀ᶠ p : ℕ in atTop, G^2-ε ≤ p*(Φ p-L^2/4) := by
  intro ε hε
  have h := (scaled_log_limit hL G).eventually (eventually_gt_nhds (sub_lt_self _ hε))
  filter_upwards [eventually_gt_atTop 0,hcut,lowerTransfer,h] with p hp hc ht hs
  have hr : 0 ≤ (p:ℝ) := by positivity
  obtain ⟨ha,he⟩ := normalized_trial hp hL hG hc
  change G^2-ε < (p:ℝ)*Real.log (normFactor p L G) at hs
  exact hs.le.trans <| mul_le_mul_of_nonneg_left (by linarith [ht ha]) hr

#print axioms disagreement_identity
#print axioms total_agreement_loss
#print axioms loss_point
#print axioms cost_le
#print axioms normalized_trial
#print axioms strict_unfrozen_lower

end Paper3.UnfrozenLower
