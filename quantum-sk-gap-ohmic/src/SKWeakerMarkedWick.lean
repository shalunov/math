module
public import SKContactCeiling

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ t : ℝ}

def exactAmpLoad (β t : ℝ) (i : Bond n) (p : History n) : ℝ := t*siteLoad β i p

theorem exact_marked_amp_score (hn : 0 < n) (β t : ℝ) (K : Kern) (g : Sample n) (p : History n) :
    gScore (localMark β K) (exactAmpLoad β t) 1 (renorm 1) g p =
      t * Gaction β g p + n * markTerm β (-(t^2*β^2/4)) K p := by
  have s : (∑ i : Bond n, (g i * (t*clockCoeff β p i) +
        -(1^2/2 : ℝ) * ((t*clockCoeff β p i)*(t*clockCoeff β p i)))) =
      t*Gaction β g p - (t^2/2)*∑ i,clockCoeff β p i*clockCoeff β p i := by
    rw [Gaction,linear,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp only [gScore,localMark,exactAmpLoad,siteLoad,renorm,Pi.one_apply,one_mul]
  rw [s,clockCoeff_product hn]
  unfold markTerm Qblock
  ring

theorem exact_marked_amp_wick (hn : 0 < n) (Γ β t : ℝ) (K : Kern) :
    correctedPressure n Γ β t K =
      wickValue (freeLoops n Γ β) (localMark β K) (exactAmpLoad β t) / n := by
  unfold correctedPressure quenched samplePressure wickValue gValue gLog expoZ
  rw [integral_div]
  simp_rw [exact_marked_amp_score hn]
  rfl

theorem exact_marked_amp_rail (hn : 0 < n) (hb : 0 < β) (Γ t : ℝ) (K : Kern) :
    correctedPressure n Γ β t K =
      wickValue ((freeLoops n Γ β).map (rail β)) (railMark K)
        (fun i r => t*rails β r i) / n := by
  have q := wick_push (μ:=freeLoops n Γ β) (railMark K)
    (fun (i : Bond n) (r : Rail n) => t*rails β r i) (railMark_m K n)
    (fun i => measurable_const.mul (rails_m β i)) (rail_m β)
  rw [exact_marked_amp_wick hn,q]
  simp_rw [railMark_eq hb.le,rails_eq hb.le]
  rfl

theorem exact_rail_load_scale (β t : ℝ) (r : Rail n) (i : Bond n) :
    rails (t*β) r i = t*rails β r i := by
  have e (x : ℝ) : fieldCoeff (t*β) (unrollRail r x) i =
      t*fieldCoeff β (unrollRail r x) i := by unfold fieldCoeff; ring
  simp only [rails,coeff,e,integral_const_mul]

/-- The checked unmarked amplitude rescaling extends to an arbitrary
unit-clock mark, including the quadratic Wick compensation. -/
theorem exact_marked_corrected_amp_rescale (hg : 0 ≤ Γ) (hb : 0 < β) (ht : 0 < t)
    (hn : 0 < n) (K : Kern) :
    correctedPressure n Γ β t K = correctedPressure n (Γ/t) (t*β) 1 K := by
  rw [exact_marked_amp_rail hn hb,exact_marked_amp_rail hn (mul_pos ht hb),
    free_time_scale hg hb ht]
  simp only [one_mul,exact_rail_load_scale]

/-- Decreasing the quenched amplitude raises the Wick-corrected
pressure at the same mark; this is not a change of annealed variance. -/
theorem exact_corrected_weaker_finite (hg : 0 ≤ Γ) (hb : 0 < β)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hn : 0 < n) (K : Kern) :
    correctedPressure n Γ β 1 K ≤ correctedPressure n Γ β t K := by
  have := free_prob hg hb n
  rw [exact_marked_amp_wick hn,exact_marked_amp_wick hn]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply wick_compare (local_tilt_tame β K n)
    (fun i => tame_mul (tame_const 1) (site_tame β i))
    (fun i => tame_mul (tame_const t) (site_tame β i))
  intro p q
  simp only [one_mul,siteLoad]
  rw [show (∑ i : Bond n, (t*clockCoeff β p i)*(t*clockCoeff β q i)) =
      t^2*∑ i : Bond n, clockCoeff β p i*clockCoeff β q i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring),
    clockCoeff_product hn]
  apply mul_le_of_le_one_left (by positivity)
  simpa using pow_le_pow_left₀ ht0 ht1 2

theorem exact_corrected_weaker_same_mark (hg : 0 ≤ Γ) (hb : 0 < β)
    (ht : 0 < t) (ht1 : t ≤ 1) (X : Kern) :
    physicalF Γ β X ≤ physicalF (Γ/t) (t*β) X := by
  apply le_of_tendsto_of_tendsto (physicalF_exact hg hb X)
    (physicalF_exact (div_nonneg hg ht.le) (mul_pos ht hb) X)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← exact_marked_corrected_amp_rescale hg hb ht hn]
  exact exact_corrected_weaker_finite hg hb ht.le ht1 hn X

/-- A scalar touch at the base persists at precisely the SAME
linear mark at every weaker positive amplitude. This is not an
identification of a nearby unmarked optimizer. -/
theorem exact_scalar_touch_persists_lower_amp (hg : 0 ≤ Γ) (hb : 0 < β)
    (ht : 0 < t) (ht1 : t ≤ 1) {X : Kern}
    (l : ringFree Γ β X ≤ physicalF Γ β X) :
    physicalF (Γ/t) (t*β) X = ringFree Γ β X := by
  have h := contact_ring_upper (div_nonneg hg ht.le) (mul_pos ht hb) X
  rw [ring_scale hg hb ht] at h
  exact le_antisymm h (l.trans (exact_corrected_weaker_same_mark hg hb ht ht1 X))

/-- The exact physical smaller-amplitude pressure admits ANY field
competitor, using the actual corrected F in rescaled parameters. -/
theorem exact_smaller_amp_field_competitor (hg : 0 ≤ Γ) (hb : 0 < β) (ht : 0 < t) (X : Kern) :
    physicalF (Γ/t) (t*β) X - ‖X‖^2/(β^2*t^2) ≤ ampLimit Γ β t := by
  have g := div_nonneg hg ht.le
  have b := mul_pos ht hb
  have f := physicalF_exact g b
  obtain ⟨Z,z⟩ := all_marks_attain g b f 0
  have e := amp_contact hg hb ht z
  let a := circleScale β t
  have ha : 0 < a := by unfold a circleScale; positivity
  let V := (1/(2*a)) • X
  have hv : (2*a) • V = X := by
    change (2*a) • ((1/(2*a)) • X)=X
    rw [smul_smul,show (2*a)*(1/(2*a))=1 by field_simp [ha.ne'],one_smul]
  have hp := le_ciSup (contact_bdd g b f 0) V
  change contactValue _ _ 0 V ≤ envelope _ _ 0 at hp
  change contactValue _ _ _ _ = _ at z
  rw [← z,contactValue,contactValue,shiftedMark,shiftedMark,zero_add,zero_add,
    show (t*β)^2/4=a by unfold a circleScale; ring,hv] at hp
  change physicalF (Γ/t) (t*β) X-a*‖V‖^2 ≤
    physicalF (Γ/t) (t*β) (ringField β t Z)-a*‖Z‖^2 at hp
  have hcost : a*‖V‖^2 = ‖X‖^2/(β^2*t^2) := by
    change a*‖(1/(2*a)) • X‖^2=‖X‖^2/(β^2*t^2)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    unfold a circleScale
    field_simp [hb.ne',ht.ne']; ring
  rw [hcost,← e] at hp
  exact hp

theorem exact_smaller_amp_fixed_touch_competitor (hg : 0 ≤ Γ) (hb : 0 < β)
    (ht : 0 < t) (ht1 : t ≤ 1) {X : Kern}
    (l : ringFree Γ β X ≤ physicalF Γ β X) :
    ringFree Γ β X - ‖X‖^2/(β^2*t^2) ≤ ampLimit Γ β t := by
  rw [← exact_scalar_touch_persists_lower_amp hg hb ht ht1 l]
  exact exact_smaller_amp_field_competitor hg hb ht X

end SK
end
end
#print axioms SK.exact_marked_amp_score
#print axioms SK.exact_marked_amp_wick
#print axioms SK.exact_marked_amp_rail
#print axioms SK.exact_rail_load_scale
#print axioms SK.exact_marked_corrected_amp_rescale
#print axioms SK.exact_corrected_weaker_finite
#print axioms SK.exact_corrected_weaker_same_mark
#print axioms SK.exact_scalar_touch_persists_lower_amp
#print axioms SK.exact_smaller_amp_field_competitor
#print axioms SK.exact_smaller_amp_fixed_touch_competitor
