module
public import DLREnergy


/-! Joint -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}

theorem signCoordP (t : ℝ) : Measurable (fun y => signP y t) :=
  (measurable_of_countable sg).comp (bitMeas t)

theorem signJointP (g : Grid) : Measurable (fun z : PathP × ℝ => signP z.1 z.2) := by
  let v := fun m (z : PathP × ℝ) => ∑ j,
      (cellP g m j).indicator (fun _ => signP z.1 (site g m j)) z.2
  refine measurable_of_tendsto_metrizable (f:=v) ?_ (tendsto_pi_nhds.mpr ?_)
  · intro m
    apply Finset.measurable_fun_sum
    intro j _
    exact ((signCoordP _).comp measurable_fst).indicator
      (measurableSet_Ico.preimage measurable_snd)
  intro z
  apply (rightSignP g z.1 z.2).congr'
  filter_upwards [cellEvent g z.2] with m h
  dsimp only [v]
  rw [sum_eq_single_of_mem _ (mem_univ (sampleIndex g m z.2)),Set.indicator_of_mem h]
  · rfl
  · intro k _ e
    exact Set.indicator_of_notMem (fun a => e (cellUnique g m a h)) _

theorem exteriorMeasP (g : Grid) (sk : Spectral K) (T t : ℝ) :
    Measurable (fun z => exteriorP K T z t) := by
  let F := fun z u => K u * outsideP T z (t-u)
  have a : Measurable (Function.uncurry F) := by
    apply ((specContinuous sk).measurable.comp measurable_snd).mul
    have v : Measurable (fun p : PathP × ℝ => t-p.2) := measurable_const.sub measurable_snd
    exact Measurable.ite (measurableSet_lt measurable_const v.norm)
      ((signJointP g).comp (measurable_fst.prodMk v)) measurable_const
  exact (a.stronglyMeasurable.integral_prod_right (ν:=volume)).measurable

theorem meshMeasP (g : Grid) (sk : Spectral K) (m : ℕ) (T h : ℝ) :
    Measurable (Function.uncurry (meshActP g m T h K)) := by
  have v (j : SiteAt g m) : Measurable (fun a : PathP × PathP =>
      maskP T (site g m) (sampleP (site g m) a.2) j) := by
    unfold maskP
    split
    · exact (signCoordP _).comp measurable_snd
    · exact measurable_const
  have u (j : SiteAt g m) : Measurable (fun a : PathP × PathP =>
      h+exteriorP K T a.1 (site g m j)) :=
    measurable_const.add ((exteriorMeasP g sk _ _).comp measurable_fst)
  apply Measurable.add
  · exact measurable_const.mul (Finset.measurable_fun_sum _ fun j _ => (v j).mul (u j))
  · exact measurable_const.mul (Finset.measurable_fun_sum _ fun j _ =>
      Finset.measurable_fun_sum _ fun k _ => ((v j).mul_const _).mul (v k))

theorem lineMeasP (g : Grid) (sk : Spectral K) (hi : Integrable K) (T h : ℝ) :
    Measurable (Function.uncurry (lineActP T h K)) :=
  measurable_of_tendsto_metrizable (fun m => meshMeasP g sk m T h)
    (tendsto_pi_nhds.mpr fun a => meshPass g T h sk hi a.1 a.2)

theorem lineBoundP (g : Grid) (sk : Spectral K) (hi : Integrable K) (T h : ℝ) (z y : PathP) :
    |lineActP T h K z y| ≤ actCapP T h K := by
  apply le_of_tendsto (meshPass g T h sk hi z y).abs
  filter_upwards [g.fine.eventually (gt_mem_nhds zero_lt_one)] with m e
  exact meshBound g T h (bath_profile sk hi) z y e.le

end Marked
end
end

/-! Glue -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}

def stitchP (T : ℝ) (z y : PathP) (u : ℝ) :=
  if u ∈ Set.Ico (-T) T then bitP y u else bitP z u

theorem stitchDisc (T : ℝ) (z y : PathP) : {u | ¬ ContinuousAt (stitchP T z y) u}.Countable := by
  refine Set.Countable.mono ?_ (((z.property.2.1.union y.property.2.1).insert T).insert (-T))
  intro u h
  by_contra e
  simp only [Set.mem_insert_iff,Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at e
  apply h
  have cz : ContinuousAt (bitP z) u := e.2.2.1
  have cy : ContinuousAt (bitP y) u := e.2.2.2
  rcases lt_or_gt_of_ne e.1 with a|a
  · apply cz.congr
    filter_upwards [gt_mem_nhds a] with t w
    simp [stitchP,w.not_ge]
  rcases lt_or_gt_of_ne e.2.1 with b|b
  · apply cy.congr
    filter_upwards [lt_mem_nhds a,gt_mem_nhds b] with t r s
    simp [stitchP,r.le,s]
  · apply cz.congr
    filter_upwards [lt_mem_nhds b] with t w
    simp [stitchP,w.not_gt]

theorem stitchRight (T : ℝ) (z y : PathP) (u : ℝ) :
    ContinuousWithinAt (stitchP T z y) (Set.Ici u) u := by
  by_cases l : u < -T
  · refine (z.property.2.2 u).congr_of_eventuallyEq ?_ (by simp [stitchP,l.not_ge,bitP])
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds l)] with t w
    simp [stitchP,w.not_ge,bitP]
  by_cases r : u < T
  · have d := not_lt.mp l
    refine (y.property.2.2 u).congr_of_eventuallyEq ?_ (by simp [stitchP,d,r,bitP])
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds r),self_mem_nhdsWithin] with t w q
    simp [stitchP,d.trans q,w,bitP]
  · refine (z.property.2.2 u).congr_of_eventuallyEq ?_ (by simp [stitchP,r,bitP])
    filter_upwards [self_mem_nhdsWithin] with t w
    simp [stitchP,((not_lt.mp r).trans w).not_gt,bitP]

def glueP (T : ℝ) (z y : PathP) : PathP :=
  ⟨stitchP T z y,Measurable.ite measurableSet_Ico (bitPath y) (bitPath z),
    stitchDisc T z y, stitchRight T z y⟩

theorem glueMeas (T : ℝ) : Measurable (Function.uncurry (glueP T)) := by
  have m : Measurable (fun p : PathP × PathP => stitchP T p.1 p.2) := by
    apply measurable_pi_lambda
    intro u
    unfold stitchP
    by_cases w : u ∈ Set.Ico (-T) T
    · simp only [if_pos w];exact (bitMeas u).comp measurable_snd
    · simp only [if_neg w];exact (bitMeas u).comp measurable_fst
  exact m.subtype_mk

theorem glueInside (T : ℝ) (z y : PathP) {t : ℝ} (h : |t| < T) :
    bitP (glueP T z y) t = bitP y t := by
  exact if_pos ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2⟩

theorem glueOutside (T : ℝ) (z y : PathP) (e : y ∈ pinnedP T (bitP z (-T)) (bitP z T))
    (t : ℝ) (h : T ≤ |t|) : bitP (glueP T z y) t = bitP z t := by
  change stitchP T z y t = _
  rw [stitchP]
  split
  · next w =>
    rcases le_abs.mp h with a|a
    · exact (a.not_gt w.2).elim
    · rw [show t = -T by linarith [w.1]]
      exact e.1
  · rfl

end Marked
end
end

/-! Gibbs -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}

def pinSetP (T : ℝ) (z : PathP) := pinnedP T (bitP z (-T)) (bitP z T)
def lineWtP (T h : ℝ) (K : ℝ → ℝ) (z y : PathP) :=
  if bitP y (-T) = bitP z (-T) ∧ bitP y T = bitP z T then Real.exp (lineActP T h K z y) else 0
def normP (μ : Measure PathP) (T h : ℝ) (K : ℝ → ℝ) (z : PathP) :=
  ∫ y, lineWtP T h K z y ∂μ
def condP (μ : Measure PathP) (T h : ℝ) (K : ℝ → ℝ) (f : PathP → ℝ) (z : PathP) :=
  (∫ y, lineWtP T h K z y * f (glueP T z y) ∂μ) / normP μ T h K z

theorem wtNN (T h : ℝ) (K : ℝ → ℝ) (z y : PathP) : 0 ≤ lineWtP T h K z y := by
  unfold lineWtP;split;exact (Real.exp_pos _).le;exact le_rfl

theorem wtSupport (T h : ℝ) (K : ℝ → ℝ) (z : PathP) :
    Function.support (lineWtP T h K z) = pinSetP T z := by
  ext y
  simp [Function.mem_support,lineWtP,pinSetP,pinnedP,Real.exp_ne_zero]

theorem wtMeas (g : Grid) (sk : Spectral K) (hi : Integrable K) (T h : ℝ) :
    Measurable (Function.uncurry (lineWtP T h K)) :=
  Measurable.ite ((measurableSet_eq_fun ((bitMeas (-T)).comp measurable_snd)
    ((bitMeas (-T)).comp measurable_fst)).inter
      (measurableSet_eq_fun ((bitMeas T).comp measurable_snd) ((bitMeas T).comp measurable_fst)))
    (lineMeasP g sk hi T h).exp measurable_const

theorem wtBound (g : Grid) (sk : Spectral K) (hi : Integrable K) (T h : ℝ) (z y : PathP) :
    ‖lineWtP T h K z y‖ ≤ Real.exp (actCapP T h K) := by
  rw [Real.norm_eq_abs,abs_of_nonneg (wtNN _ _ _ _ _),lineWtP]
  split
  · exact Real.exp_le_exp.mpr ((le_abs_self _).trans (lineBoundP g sk hi T h z y))
  · exact (Real.exp_pos _).le

variable [IsProbabilityMeasure μ]

theorem wtInt (g : Grid) (sk : Spectral K) (hi : Integrable K) (T h : ℝ) (z : PathP) :
    Integrable (lineWtP T h K z) μ :=
  (integrable_const _).mono'
    (((wtMeas g sk hi T h).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (ae_of_all _ (wtBound g sk hi T h z))

theorem normPosP (g : Grid) (a : 0 < Γ) (sk : Spectral K) (hi : Integrable K)
    (p : RateP Γ μ) (t : 0 < T) (h : ℝ) (z : PathP) : 0 < normP μ T h K z := by
  rw [normP,integral_pos_iff_support_of_nonneg (show 0 ≤ lineWtP T h K z from wtNN _ _ _ _)
    (wtInt g sk hi T h z),wtSupport]
  exact (ENNReal.toReal_pos_iff.mp (pinPositive p a t (bitP z (-T)) (bitP z T))).1

theorem condOneP (g : Grid) (a : 0 < Γ) (sk : Spectral K) (hi : Integrable K)
    (p : RateP Γ μ) (t : 0 < T) (h : ℝ) (z : PathP) :
    condP μ T h K (fun _ => 1) z = 1 := by
  simp only [condP,mul_one]
  exact div_self (normPosP g a sk hi p t h z).ne'

theorem condMeasP (g : Grid) (sk : Spectral K) (hi : Integrable K) (T h : ℝ)
    {f : PathP → ℝ} (b : Measurable f) : Measurable (condP μ T h K f) := by
  have s := wtMeas g sk hi T h
  have r : Measurable (Function.uncurry fun z y => lineWtP T h K z y * f (glueP T z y)) :=
    s.mul (b.comp (glueMeas T))
  exact (r.stronglyMeasurable.integral_prod_right (ν:=μ)).measurable.div
    (s.stronglyMeasurable.integral_prod_right (ν:=μ)).measurable

theorem condBoundP (g : Grid) (a : 0 < Γ) (sk : Spectral K) (hi : Integrable K)
    (p : RateP Γ μ) (t : 0 < T) (h : ℝ) (z : PathP) {f : PathP → ℝ} {C : ℝ}
    (k : ∀ y, |f y| ≤ C) : |condP μ T h K f z| ≤ C := by
  have v := normPosP g a sk hi p t h z
  rw [condP,abs_div,abs_of_pos v,div_le_iff₀ v,normP,← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((wtInt g sk hi T h z).const_mul _)
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (wtNN _ _ _ _ _),mul_comm C]
  exact mul_le_mul_of_nonneg_left (k _) (wtNN _ _ _ _ _)

omit [IsProbabilityMeasure μ] in
theorem condNonnegP (T h : ℝ) (K : ℝ → ℝ) (z : PathP) {f : PathP → ℝ} (k : ∀ y, 0 ≤ f y) :
    0 ≤ condP μ T h K f z :=
  div_nonneg (integral_nonneg fun _ => mul_nonneg (wtNN _ _ _ _ _) (k _))
    (integral_nonneg (wtNN _ _ _ _))

omit [IsProbabilityMeasure μ] in
theorem condExteriorP (T h : ℝ) (K : ℝ → ℝ) (z : PathP) (f b : PathP → ℝ)
    (outside : ∀ y : PathP, (∀ u, T ≤ |u| → bitP y u = bitP z u) → b y = b z) :
    condP μ T h K (fun y => b y * f y) z = b z * condP μ T h K f z := by
  unfold condP
  rw [← mul_div_assoc,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  by_cases u : y ∈ pinSetP T z
  · rw [outside _ (glueOutside _ _ _ u),mul_left_comm]
  · change ¬ (bitP y (-T) = bitP z (-T) ∧ bitP y T = bitP z T) at u
    rw [lineWtP,if_neg u]
    ring

end Marked
end
end


#check Marked.signCoordP
#print axioms Marked.signCoordP
#check Marked.signJointP
#print axioms Marked.signJointP
#check Marked.exteriorMeasP
#print axioms Marked.exteriorMeasP
#check Marked.meshMeasP
#print axioms Marked.meshMeasP
#check Marked.lineMeasP
#print axioms Marked.lineMeasP
#check Marked.lineBoundP
#print axioms Marked.lineBoundP
#check Marked.stitchDisc
#print axioms Marked.stitchDisc
#check Marked.stitchRight
#print axioms Marked.stitchRight
#check Marked.glueMeas
#print axioms Marked.glueMeas
#check Marked.glueInside
#print axioms Marked.glueInside
#check Marked.glueOutside
#print axioms Marked.glueOutside
#check Marked.wtNN
#print axioms Marked.wtNN
#check Marked.wtSupport
#print axioms Marked.wtSupport
#check Marked.wtMeas
#print axioms Marked.wtMeas
#check Marked.wtBound
#print axioms Marked.wtBound
#check Marked.wtInt
#print axioms Marked.wtInt
#check Marked.normPosP
#print axioms Marked.normPosP
#check Marked.condOneP
#print axioms Marked.condOneP
#check Marked.condMeasP
#print axioms Marked.condMeasP
#check Marked.condBoundP
#print axioms Marked.condBoundP
#check Marked.condNonnegP
#print axioms Marked.condNonnegP
#check Marked.condExteriorP
#print axioms Marked.condExteriorP
