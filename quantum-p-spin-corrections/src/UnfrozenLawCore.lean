module

public import UnfrozenGibbs

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Paper3.UnfrozenUpper
set_option maxHeartbeats 1200000

def clockMeasure (L : ℝ) : Measure ℝ := volume.restrict (Icc 0 L)

instance (L : ℝ) : IsFiniteMeasure (clockMeasure L) := by unfold clockMeasure; infer_instance

theorem clock_length {L : ℝ} (hL : 0≤L) : (clockMeasure L).real univ=L := by
  simp [clockMeasure,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal hL]

/-- Use the minority sign of the actual physical loop. The arbitrarily
    tied case is fixed to false here; every proof is orientation
    invariant at a tie, and only disagreement enters the variational
    expression. -/
def minoritySign (L : ℝ) (ω : Paper3.Loop) : Bool :=
  if occ (Icc 0 L) false ω ≤ occ (Icc 0 L) true ω then false else true

def mbit (L : ℝ) (ω : Paper3.Loop) (t : ℝ) : ℝ :=
  if Paper3.value ω t = minoritySign L ω then 1 else 0

def disbit (ω : Paper3.Loop) (s t : ℝ) : ℝ := if Paper3.value ω s = Paper3.value ω t then 0 else 1

def rowbit (L : ℝ) (ω : Paper3.Loop) (s t : ℝ) : ℝ :=
  (1-mbit L ω s)*mbit L ω t

theorem minoritySign_meas (L : ℝ) : Measurable (minoritySign L) :=
  Measurable.ite (measurableSet_le (occ_meas _ _) (occ_meas _ _))
    measurable_const measurable_const

theorem mbit_meas (L : ℝ) : Measurable (fun z : Paper3.Loop × ℝ => mbit L z.1 z.2) :=
  Measurable.ite (measurableSet_eq_fun Paper3.measurable_value ((minoritySign_meas L).comp measurable_fst))
    measurable_const measurable_const

theorem disbit_meas :
    Measurable (fun z : Paper3.Loop × (ℝ × ℝ) => disbit z.1 z.2.1 z.2.2) :=
  Measurable.ite (measurableSet_eq_fun
    (Paper3.measurable_value.comp (f := fun z : Paper3.Loop × ℝ × ℝ => (z.1, z.2.1)) (measurable_fst.prodMk measurable_snd.fst))
    (Paper3.measurable_value.comp (f := fun z : Paper3.Loop × ℝ × ℝ => (z.1, z.2.2)) (measurable_fst.prodMk measurable_snd.snd)))
    measurable_const measurable_const

theorem rowbit_meas (L : ℝ) :
    Measurable (fun z : Paper3.Loop × (ℝ × ℝ) => rowbit L z.1 z.2.1 z.2.2) :=
  (measurable_const.sub ((mbit_meas L).comp (f := fun z : Paper3.Loop × ℝ × ℝ => (z.1, z.2.1)) (measurable_fst.prodMk measurable_snd.fst))).mul
    ((mbit_meas L).comp (f := fun z : Paper3.Loop × ℝ × ℝ => (z.1, z.2.2)) (measurable_fst.prodMk measurable_snd.snd))

theorem mbit_bounds (L : ℝ) (ω : Paper3.Loop) (t : ℝ) : 0≤mbit L ω t ∧ mbit L ω t≤1 := by
  unfold mbit; split <;> norm_num

theorem disbit_bounds (ω : Paper3.Loop) (s t : ℝ) : 0≤disbit ω s t ∧ disbit ω s t≤1 := by
  unfold disbit; split <;> norm_num

theorem rowbit_bounds (L : ℝ) (ω : Paper3.Loop) (s t : ℝ) : 0≤rowbit L ω s t ∧ rowbit L ω s t≤1 := by
  unfold rowbit mbit
  split <;> split <;> norm_num

theorem static_mbit {L : ℝ} (hL : 0<L) (ω : Paper3.Loop) (h0 : ω.2.1=0) (t : ℝ) :
    mbit L ω t=0 := by
  have hv (x : ℝ) : Paper3.value ω x = ω.1 := by simp [Paper3.value,h0]
  have hs (b : Bool) : occ (Icc 0 L) b ω = if ω.1=b then L else 0 := by
    unfold occ
    simp_rw [hv]
    by_cases hb : ω.1=b
    · simp [hb,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal hL.le]
    · simp [hb]
  unfold mbit minoritySign
  rw [hv,hs false,hs true]
  cases hw : ω.1 <;> simp [hL.not_ge,hL.le]

theorem mbit_active {L : ℝ} (hL : 0<L) (ω : Paper3.Loop) (t : ℝ) :
    mbit L ω t ≤ activeLoop ω := by
  by_cases hs : ω.2.1=0
  · simp [activeLoop,hs,static_mbit hL ω hs t]
  · exact (mbit_bounds L ω t).2.trans_eq (by simp [activeLoop,hs])

theorem disbit_active (ω : Paper3.Loop) (s t : ℝ) : disbit ω s t ≤ activeLoop ω := by
  by_cases hs : ω.2.1=0
  · simp [disbit,activeLoop,Paper3.value,hs]
  · exact (disbit_bounds ω s t).2.trans_eq (by simp [activeLoop,hs])

theorem disbit_mbits (L : ℝ) (ω : Paper3.Loop) (s t : ℝ) :
    disbit ω s t = mbit L ω s*(1-mbit L ω t)+(1-mbit L ω s)*mbit L ω t := by
  unfold disbit mbit
  cases Paper3.value ω s <;> cases Paper3.value ω t <;> cases minoritySign L ω <;> norm_num

theorem rowbit_le_mbit (L : ℝ) (ω : Paper3.Loop) (s t : ℝ) :
    rowbit L ω s t ≤ mbit L ω t := by
  unfold rowbit
  exact mul_le_of_le_one_left (mbit_bounds L ω t).1 (by linarith [(mbit_bounds L ω s).1])

theorem rowbit_le_disbit (L : ℝ) (ω : Paper3.Loop) (s t : ℝ) :
    rowbit L ω s t ≤ disbit ω s t := by
  rw [disbit_mbits L]; unfold rowbit
  nlinarith [mul_nonneg (mbit_bounds L ω s).1 (sub_nonneg.mpr (mbit_bounds L ω t).2)]

theorem disbit_le_sum (L : ℝ) (ω : Paper3.Loop) (s t : ℝ) :
    disbit ω s t ≤ mbit L ω s+mbit L ω t := by
  rw [disbit_mbits L]
  nlinarith [mul_nonneg (mbit_bounds L ω s).1 (mbit_bounds L ω t).1]

def minorOcc (L : ℝ) (C : Set ℝ) (ω : Paper3.Loop) : ℝ :=
  ∫ t in C, mbit L ω t

theorem minorOcc_eq (L : ℝ) (C : Set ℝ) (ω : Paper3.Loop) :
    minorOcc L C ω = occ C (minoritySign L ω) ω := rfl

theorem minorOcc_full {L : ℝ} (ω : Paper3.Loop) :
    minorOcc L (Icc 0 L) ω=occFold (Icc 0 L) ω := by
  rw [minorOcc_eq]
  unfold minoritySign occFold
  split <;> simp [min_eq_left, min_eq_right, * , le_of_lt, lt_of_not_ge]

theorem minorOcc_compl_prod {L : ℝ} {C : Set ℝ} (hCL : C⊆Icc 0 L) (ω : Paper3.Loop) :
    minorOcc L C ω*(volume.real C-minorOcc L C ω) =
      occFold C ω * (volume.real C-occFold C ω) := by
  rw [minorOcc_eq]
  unfold occFold
  have h := occ_sum hCL ω
  rcases le_total (occ C false ω) (occ C true ω) with hb|hb
  · rw [min_eq_left hb]
    cases minoritySign L ω <;> nlinarith
  · rw [min_eq_right hb]
    cases minoritySign L ω <;> nlinarith

def mprob (L : ℝ) (ν : Measure Paper3.Loop) (t : ℝ) := ∫ ω, mbit L ω t ∂ν
def dprob (ν : Measure Paper3.Loop) (s t : ℝ) := ∫ ω, disbit ω s t ∂ν
def rprob (L : ℝ) (ν : Measure Paper3.Loop) (s t : ℝ) := ∫ ω, rowbit L ω s t ∂ν
def actProb (ν : Measure Paper3.Loop) : ℝ := ∫ ω, activeLoop ω ∂ν

theorem mprob_meas (L : ℝ) (ν : Measure Paper3.Loop) [SFinite ν] : Measurable (mprob L ν) :=
  (((mbit_meas _).comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable

theorem dprob_meas (ν : Measure Paper3.Loop) [SFinite ν] : Measurable (fun z : ℝ × ℝ => dprob ν z.1 z.2) :=
  ((disbit_meas.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable

theorem rprob_meas (L : ℝ) (ν : Measure Paper3.Loop) [SFinite ν] :
    Measurable (fun z : ℝ × ℝ => rprob L ν z.1 z.2) :=
  (((rowbit_meas _).comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable

theorem integrable_bit_general {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, 0≤f x ∧ f x≤1) :
    Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]; exact (hb x).2)

end Paper3.UnfrozenUpper
