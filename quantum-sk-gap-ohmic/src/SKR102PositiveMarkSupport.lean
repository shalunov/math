module

public import SKMarkedSupport
public import SKReplicaCost
public import SKStaticCoordinate
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped Topology RealInnerProductSpace ENNReal

namespace SK

/-- Fixed sample, physical Gibbs to physical Gibbs at the same beta,
transverse field, and original disorder. No retouch or scalar selection. -/
theorem original_linear_mark_cost {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {n : ℕ} (g : Sample n) (K J : Kern) :
    Costs (tiltedPathLaw Γ β K g) (tiltedPathLaw Γ β J g)
      (2*((n:ℝ)*‖K-J‖)) := by
  let m := (n:ℝ)*‖K-J‖
  let wK := pathWeight β 1 0 K g
  let wJ := pathWeight β 1 0 J g
  let μ := freeLoops n Γ β
  have dir (p : History n) : wK p = Real.exp (localMark β (K-J) p)*wJ p := by
    unfold wK wJ pathWeight markTerm localMark
    rw [←Real.exp_add,inner_sub_left]
    congr 1
    ring
  have bnd (p : History n) : |localMark β (K-J) p|≤m := by
    unfold m localMark
    rw [abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
      (mul_le_of_le_one_right (norm_nonneg _) (cross_unit ..))) (Nat.cast_nonneg _)
  have lo (p : History n) : Real.exp (-m)*wJ p≤wK p := by
    rw [dir p]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (bnd p)).1)
      (Real.exp_pos _).le
  have hi (p : History n) : wK p≤Real.exp m*wJ p := by
    rw [dir p]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (bnd p)).2)
      (Real.exp_pos _).le
  have iJ : Integrable wJ μ := weight_int hg hb 1 0 J g
  have iK : Integrable wK μ := weight_int hg hb 1 0 K g
  have z : Real.exp (-m)*volumeZ Γ β 1 0 J g ≤ volumeZ Γ β 1 0 K g := by
    change Real.exp (-m)*(∫ p,wJ p ∂μ)≤∫ p,wK p ∂μ
    rw [←integral_const_mul]
    exact integral_mono (iJ.const_mul _) iK lo
  intro A hA
  rw [tilted_real hg hb K g hA,tilted_real hg hb J g hA,div_le_iff₀ (volume_pos hg hb 1 0 K g)]
  change (∫ p in A,wK p ∂μ)≤
    (Real.exp (2*m)*((∫ p in A,wJ p ∂μ)/volumeZ Γ β 1 0 J g))*volumeZ Γ β 1 0 K g
  have hn : 0≤∫ p in A,wJ p ∂μ := integral_nonneg (fun _=> (Real.exp_pos _).le)
  have hN : (∫ p in A,wK p ∂μ)≤Real.exp m*(∫ p in A,wJ p ∂μ) := by
    rw [←integral_const_mul]
    exact integral_mono iK.integrableOn ((iJ.const_mul _).integrableOn) hi
  apply hN.trans
  calc
    _ = (Real.exp (2*m)*((∫ p in A,wJ p ∂μ)/volumeZ Γ β 1 0 J g))*
        (Real.exp (-m)*volumeZ Γ β 1 0 J g) := by
      rw [show 2*m=m+m by ring,Real.exp_add,Real.exp_neg]
      field_simp [(volume_pos hg hb 1 0 J g).ne', (Real.exp_pos m).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left z
      (mul_nonneg (Real.exp_pos _).le (div_nonneg hn (volume_pos hg hb 1 0 J g).le))

/-- An honest strict unmarked original pair-event rate survives a small
physical mark and any separately controlled selected-law density cost. -/
theorem original_mark_preserves_pair_event_rate {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {n : ℕ} (g : Sample n) (K : Kern) (A : Set (Replicas n)) {c b : ℝ}
    (hK : 4*‖K‖≤c/2) (hbias : 2*b≤(n:ℝ)*(c/4))
    (hRate : ((tiltedPathLaw Γ β 0 g).prod (tiltedPathLaw Γ β 0 g)).real A ≤
      Real.exp (-(n:ℝ)*c))
    {μ : Measure (History n)} [IsProbabilityMeasure μ]
    (hμ : Costs μ (tiltedPathLaw Γ β K g) b) :
    (μ.prod μ).real A≤Real.exp (-(n:ℝ)*(c/4)) := by
  let _ := tilted_prob hg hb K g
  let _ := tilted_prob hg hb (0:Kern) g
  have h := cost_chain hμ (original_linear_mark_cost hg hb g K 0)
  have q := cost_prod h A
  refine q.trans ((mul_le_mul_of_nonneg_left hRate (Real.exp_pos _).le).trans ?_)
  rw [←Real.exp_add,Real.exp_le_exp,sub_zero]
  have p := mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg n)
  linarith only [p,hbias]

/-- Literal scalar overlap, not a surrogate function or an average of
independent disorder draws. -/
def originalScalarBand (β : ℝ) {n : ℕ} (p : Replicas n) : ↥Band :=
  ⟨staticCoord β p,abs_le.mp (static_abs β p)⟩

theorem originalScalarBand_meas (β : ℝ) (n : ℕ) :
    Measurable (originalScalarBand β (n:=n)) :=
  (static_tame β n).1.subtype_mk

/-- Weak limit support is controlled by the original exponential event
tail at the SAME fixed positive mark. No weak upper semicontinuity of
maximum support, or nonzero mass atom assumption, is used. -/
theorem original_marked_selected_scalar_support_le {Γ β r c : ℝ}
    (hg : 0≤Γ) (hb : 0<β) (hc : 0<c) {K : Kern} (hK : 4*‖K‖≤c/2)
    {N : ℕ→ℕ} (hN : Tendsto N atTop atTop) (g : ∀ j, Sample (N j))
    (μ : ∀ j, Measure (History (N j))) [∀ j, IsProbabilityMeasure (μ j)]
    (b : ℕ→ℝ)
    (hRate : ∀ᶠ j in atTop,
      ((tiltedPathLaw Γ β 0 (g j)).prod (tiltedPathLaw Γ β 0 (g j))).real
        {p | r<staticCoord β p} ≤ Real.exp (-(N j:ℝ)*c))
    (hCost : ∀ᶠ j in atTop, Costs (μ j) (tiltedPathLaw Γ β K (g j)) (b j) ∧
      2*b j≤(N j:ℝ)*(c/4))
    (L : ℕ→ProbabilityMeasure ↥Band) {α : ProbabilityMeasure ↥Band}
    (hL : Tendsto L atTop (𝓝 α))
    (hMap : ∀ j, (L j).toMeasure=((μ j).prod (μ j)).map (originalScalarBand β)) :
    ∀ z∈α.toMeasure.support,z.val≤r := by
  let U : Set ↥Band := {z|r<z.val}
  have op : IsOpen U := isOpen_lt continuous_const continuous_subtype_val
  have e : Tendsto (fun j=>(L j).toMeasure.real U) atTop (𝓝 0) := by
    have hn : Tendsto (fun j=>(N j:ℝ)*(c/4)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hN).atTop_mul_const (by positivity)
    have hdec : Tendsto (fun j=>Real.exp (-(N j:ℝ)*(c/4))) atTop (𝓝 0) := by
      convert Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hn) using 1
      funext j
      simp only [Function.comp_apply,neg_mul]
    refine squeeze_zero' (Eventually.of_forall fun _=>measureReal_nonneg) ?_ hdec
    filter_upwards [hRate,hCost] with j hj hJ
    have a := original_mark_preserves_pair_event_rate hg hb (g j) K
      {p | r<staticCoord β p} hK hJ.2 hj hJ.1
    rw [hMap j,measureReal_def,Measure.map_apply (originalScalarBand_meas β _) op.measurableSet]
    exact a
  have l : Tendsto (fun j=>(L j).toMeasure U) atTop (𝓝 0) := by
    have t := ENNReal.tendsto_ofReal e
    rw [ENNReal.ofReal_zero] at t
    exact t.congr (fun _=> ENNReal.ofReal_toReal (measure_ne_top _ _))
  have zero : α.toMeasure U=0 := nonpos_iff_eq_zero.mp
    ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hL op).trans_eq l.liminf_eq)
  intro z hz
  by_contra! q
  exact (ne_of_gt ((Measure.mem_support_iff_forall _).mp hz U (op.mem_nhds q))) zero

end SK

#print axioms SK.original_linear_mark_cost
#print axioms SK.original_mark_preserves_pair_event_rate
#print axioms SK.originalScalarBand_meas
#print axioms SK.original_marked_selected_scalar_support_le
