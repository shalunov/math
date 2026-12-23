module
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Init.Omega
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Nat.Find
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Data.List.OfFn

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators MeasureTheory ProbabilityTheory

namespace InvariantsUniversality.Transport.SharpRepair

variable {Z : Type*} [MeasurableSpace Z]

/-- A step arriving at a vertex and then keeping the prescribed fraction
of mass there. -/
noncomputable def keepArrival (κ : Kernel Z Z) (h : Z → ℝ≥0∞) (μ : Measure Z) : Measure Z :=
  (κ ∘ₘ μ).withDensity h

theorem keepArrival_add (κ : Kernel Z Z) (h : Z → ℝ≥0∞) (μ ν : Measure Z) :
    keepArrival κ h (μ + ν) = keepArrival κ h μ + keepArrival κ h ν := by
  simp only [keepArrival,Measure.comp_add,withDensity_add_measure]

theorem keepArrival_mono (κ : Kernel Z Z) (h : Z → ℝ≥0∞) {μ ν : Measure Z} (hμν : μ ≤ ν) :
    keepArrival κ h μ ≤ keepArrival κ h ν := by
  have hComp : κ ∘ₘ μ ≤ κ ∘ₘ ν := by
    apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.bind_apply hs κ.aemeasurable,Measure.bind_apply hs κ.aemeasurable]
    exact lintegral_mono' hμν le_rfl
  apply Measure.le_iff.mpr
  intro s hs
  rw [keepArrival,keepArrival,withDensity_apply h hs,withDensity_apply h hs]
  exact lintegral_mono' (Measure.restrict_mono (fun _ hx => hx) hComp) le_rfl

theorem keepArrival_zero (κ : Kernel Z Z) (h : Z → ℝ≥0∞) :
    keepArrival κ h 0 = 0 := by
  have hZero : κ ∘ₘ (0 : Measure Z) = 0 := by
    ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable]
    simp
  simp [keepArrival,hZero]

noncomputable def arrivalsIter (κ : Kernel Z Z) (h : Z → ℝ≥0∞) (a : Measure Z) : ℕ → Measure Z
  | 0 => a
  | n + 1 => keepArrival κ h (arrivalsIter κ h a n)

private theorem keepArrival_sum_range (κ : Kernel Z Z) (h : Z → ℝ≥0∞)
    (f : ℕ → Measure Z) (n : ℕ) :
    keepArrival κ h (∑ k ∈ Finset.range n, f k) =
      ∑ k ∈ Finset.range n, keepArrival κ h (f k) := by
  induction n with
  | zero => simp [keepArrival_zero]
  | succ n ih => simp only [Finset.sum_range_succ,keepArrival_add,ih]

/-- The actual bounded sum of occupation measures, not just a bound on
each individual step. This is the induction in the printed edge-flow proof. -/
theorem arrivalsIter_occupation_le (κ : Kernel Z Z) (h : Z → ℝ≥0∞)
    (a o : Measure Z) (hBudget : a + keepArrival κ h o = o) (n : ℕ) :
    (∑ k ∈ Finset.range n, arrivalsIter κ h a k) ≤ o := by
  induction n with
  | zero => simpa only [Finset.range_zero,Finset.sum_empty] using (Measure.zero_le o)
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have he : (∑ k ∈ Finset.range n, arrivalsIter κ h a (k+1)) =
        keepArrival κ h (∑ k ∈ Finset.range n, arrivalsIter κ h a k) := by
      rw [keepArrival_sum_range]
      rfl
    rw [he,show arrivalsIter κ h a 0 = a from rfl,add_comm]
    calc
      _ ≤ a + keepArrival κ h o := add_le_add_right (keepArrival_mono κ h ih) a
      _ = o := hBudget

/-- Countable occupation is already a physical measure below the old budget. -/
theorem arrivalsIter_total_occupation_le (κ : Kernel Z Z) (h : Z → ℝ≥0∞)
    (a o : Measure Z) (hBudget : a + keepArrival κ h o = o) :
    Measure.sum (arrivalsIter κ h a) ≤ o := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.sum_apply _ hs,ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  exact (Measure.finsetSum_apply _ _ _).symm ▸ arrivalsIter_occupation_le κ h a o hBudget n s

theorem arrivalsIter_mass_tendsto_zero (κ : Kernel Z Z) (h : Z → ℝ≥0∞)
    (a o : Measure Z) [IsFiniteMeasure o] (hBudget : a + keepArrival κ h o = o) :
    Tendsto (fun n => arrivalsIter κ h a n Set.univ) atTop (nhds 0) := by
  apply ENNReal.tendsto_atTop_zero_of_tsum_ne_top
  rw [← Measure.sum_apply _ MeasurableSet.univ]
  exact ne_top_of_le_ne_top (measure_ne_top o Set.univ)
    (arrivalsIter_total_occupation_le κ h a o hBudget Set.univ)

section DirectedFlow
variable [StandardBorelSpace Z] [Nonempty Z]

noncomputable def directedCommon (γ : Measure (Z × Z)) : Measure Z := γ.fst ⊓ γ.snd

noncomputable def directedAcceptance (γ : Measure (Z × Z)) (z : Z) : ℝ≥0∞ :=
  min ((directedCommon γ).rnDeriv γ.snd z) 1

omit [StandardBorelSpace Z] [Nonempty Z] in
theorem directedAcceptance_measurable (γ : Measure (Z × Z)) :
    Measurable (directedAcceptance γ) :=
  (Measure.measurable_rnDeriv _ _).min measurable_const

omit [StandardBorelSpace Z] [Nonempty Z] in
theorem directedAcceptance_le_one (γ : Measure (Z × Z)) (z : Z) :
    directedAcceptance γ z ≤ 1 := min_le_right ..

theorem directed_keep_reference (γ : Measure (Z × Z)) [IsFiniteMeasure γ] :
    keepArrival γ.condKernel (directedAcceptance γ) γ.fst = directedCommon γ := by
  have he : γ.condKernel ∘ₘ γ.fst = γ.snd := by
    rw [← Measure.snd_compProd,γ.disintegrate γ.condKernel]
  have hc : directedCommon γ ≤ γ.snd := inf_le_right
  have : IsFiniteMeasure (directedCommon γ) := isFiniteMeasure_of_le _ hc
  rw [keepArrival,he,withDensity_congr_ae (g := (directedCommon γ).rnDeriv γ.snd)]
  · exact Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hc)
  · filter_upwards [Measure.rnDeriv_le_one_of_le hc] with z hz
    exact min_eq_left hz

theorem directed_start_balance (γ : Measure (Z × Z)) [IsFiniteMeasure γ] :
    γ.fst - directedCommon γ + keepArrival γ.condKernel (directedAcceptance γ) γ.fst = γ.fst := by
  have hc : directedCommon γ ≤ γ.fst := inf_le_left
  have : IsFiniteMeasure (directedCommon γ) := isFiniteMeasure_of_le _ hc
  rw [directed_keep_reference,Measure.sub_add_cancel_of_le hc]

/-- The continuing physical mass is bounded by the directed flow budget
and tends to zero. No atomicity premise occurs. -/
theorem directed_visits_occupation (γ : Measure (Z × Z)) [IsFiniteMeasure γ] :
    let v := arrivalsIter γ.condKernel (directedAcceptance γ) (γ.fst - directedCommon γ)
    Measure.sum v ≤ γ.fst ∧ Tendsto (fun n => v n Set.univ) atTop (nhds 0) := by
  exact ⟨arrivalsIter_total_occupation_le _ _ _ _ (directed_start_balance γ),
    arrivalsIter_mass_tendsto_zero _ _ _ _ (directed_start_balance γ)⟩

/-- The countable sum of the actual edges traversed is dominated as
a measure by the directed input edge flow. -/
theorem directed_edges_occupation (γ : Measure (Z × Z)) [IsFiniteMeasure γ] :
    let v := arrivalsIter γ.condKernel (directedAcceptance γ) (γ.fst - directedCommon γ)
    Measure.sum (fun n => v n ⊗ₘ γ.condKernel) ≤ γ := by
  let v := arrivalsIter γ.condKernel (directedAcceptance γ) (γ.fst - directedCommon γ)
  have hv : Measure.sum v ≤ γ.fst := (directed_visits_occupation γ).1
  have hvn (n : ℕ) : v n ≤ γ.fst := by
    apply Measure.le_iff.mpr
    intro s hs
    have h := hv s
    rw [Measure.sum_apply v hs] at h
    exact (ENNReal.le_tsum n).trans h
  have hfin (n : ℕ) : IsFiniteMeasure (v n) := isFiniteMeasure_of_le _ (hvn n)
  apply Measure.le_iff.mpr
  intro s hs
  change Measure.sum (fun n => v n ⊗ₘ γ.condKernel) s ≤ γ s
  rw [Measure.sum_apply _ hs]
  have he : (∑' n, (v n ⊗ₘ γ.condKernel) s) =
      ∫⁻ z, (γ.condKernel z) (Prod.mk z ⁻¹' s) ∂Measure.sum v := by
    rw [lintegral_sum_measure]
    exact tsum_congr (fun n => Measure.compProd_apply hs)
  rw [he]
  calc
    _ ≤ ∫⁻ z, (γ.condKernel z) (Prod.mk z ⁻¹' s) ∂γ.fst := lintegral_mono' hv le_rfl
    _ = (γ.fst ⊗ₘ γ.condKernel) s := (Measure.compProd_apply hs).symm
    _ = γ s := congrArg (fun m : Measure (Z × Z) => m s) (γ.disintegrate γ.condKernel)

theorem directed_exit_reference (γ : Measure (Z × Z)) [IsFiniteMeasure γ] :
    keepArrival γ.condKernel (fun z => 1 - directedAcceptance γ z) γ.fst =
      γ.snd - directedCommon γ := by
  have he : γ.condKernel ∘ₘ γ.fst = γ.snd := by
    rw [← Measure.snd_compProd,γ.disintegrate γ.condKernel]
  have hc : IsFiniteMeasure (directedCommon γ) := isFiniteMeasure_of_le _ (show directedCommon γ ≤ γ.snd from inf_le_right)
  have hsum : (fun z => 1 - directedAcceptance γ z) + directedAcceptance γ = (fun _ => 1) := by
    funext z
    exact tsub_add_cancel_of_le (directedAcceptance_le_one γ z)
  have hMe : Measurable (fun z => 1 - directedAcceptance γ z) :=
    measurable_const.sub (directedAcceptance_measurable γ)
  have hsplit := withDensity_add_left (μ:=γ.snd) hMe (directedAcceptance γ)
  rw [hsum] at hsplit
  change γ.snd.withDensity 1 = _ at hsplit
  rw [withDensity_one] at hsplit
  have href := directed_keep_reference γ
  rw [keepArrival,he] at href
  rw [href] at hsplit
  calc
    _ = γ.snd.withDensity (fun z => 1 - directedAcceptance γ z) := by rw [keepArrival,he]
    _ = ((γ.snd.withDensity (fun z => 1 - directedAcceptance γ z)) + directedCommon γ) -
        directedCommon γ := Measure.add_sub_cancel.symm
    _ = γ.snd - directedCommon γ := congrArg (fun m : Measure Z => m - directedCommon γ) hsplit.symm

/-- All exiting mass, accumulated over every possible finite length,
fits the incoming residual of the original directed flow. -/
theorem directed_exits_occupation (γ : Measure (Z × Z)) [IsFiniteMeasure γ] :
    let v := arrivalsIter γ.condKernel (directedAcceptance γ) (γ.fst - directedCommon γ)
    Measure.sum (fun n => keepArrival γ.condKernel (fun z => 1 - directedAcceptance γ z) (v n))
      ≤ γ.snd - directedCommon γ := by
  let v := arrivalsIter γ.condKernel (directedAcceptance γ) (γ.fst - directedCommon γ)
  let h (z : Z) := 1 - directedAcceptance γ z
  have hv : Measure.sum v ≤ γ.fst := (directed_visits_occupation γ).1
  have hf : (γ.condKernel ∘ₘ Measure.sum v) = Measure.sum (fun n => γ.condKernel ∘ₘ v n) := by
    ext s hs
    rw [Measure.bind_apply hs γ.condKernel.aemeasurable,Measure.sum_apply _ hs,lintegral_sum_measure]
    exact tsum_congr (fun n => (Measure.bind_apply hs γ.condKernel.aemeasurable).symm)
  have he : Measure.sum (fun n => keepArrival γ.condKernel h (v n)) =
      keepArrival γ.condKernel h (Measure.sum v) := by
    rw [keepArrival,hf,withDensity_sum]
    rfl
  change Measure.sum (fun n => keepArrival γ.condKernel h (v n)) ≤ _
  rw [he,← directed_exit_reference γ]
  exact keepArrival_mono _ _ hv

omit [StandardBorelSpace Z] [Nonempty Z] in
/-- The survival and exit branches exactly decompose the mass of a
Markov step. This requires the actual acceptance bound, not merely a
normalization on total masses. -/
theorem keepArrival_split_mass (κ : Kernel Z Z) [IsMarkovKernel κ]
    (h : Z → ℝ≥0∞) (hMe : Measurable h) (hLe : ∀ z, h z ≤ 1) (μ : Measure Z) :
    (keepArrival κ (fun z => 1 - h z) μ) Set.univ + (keepArrival κ h μ) Set.univ = μ Set.univ := by
  have hsum : (fun z => 1 - h z) + h = (1 : Z → ℝ≥0∞) :=
    funext (fun z => tsub_add_cancel_of_le (hLe z))
  have hm : Measurable (fun z => 1 - h z) := measurable_const.sub hMe
  have he := withDensity_add_left (μ := κ ∘ₘ μ) hm h
  rw [hsum,withDensity_one] at he
  have he' := congrArg (fun m : Measure Z => m Set.univ) he
  rw [Measure.add_apply,Measure.comp_apply_univ] at he'
  exact he'.symm

/-- Exhaustion by finite exit lengths. There is no residual mass
staying on the actual directed walk forever. -/
theorem directed_exits_full_mass (γ : Measure (Z × Z)) [IsFiniteMeasure γ] :
    let v := arrivalsIter γ.condKernel (directedAcceptance γ) (γ.fst - directedCommon γ)
    (Measure.sum (fun n => keepArrival γ.condKernel (fun z => 1 - directedAcceptance γ z)
      (v n))) Set.univ = (γ.fst - directedCommon γ) Set.univ := by
  let h := directedAcceptance γ
  let a := γ.fst - directedCommon γ
  let v := arrivalsIter γ.condKernel h a
  let e (n : ℕ) := keepArrival γ.condKernel (fun z => 1 - h z) (v n)
  have hsplit (n : ℕ) : e n Set.univ + v (n + 1) Set.univ = v n Set.univ :=
    keepArrival_split_mass γ.condKernel h (directedAcceptance_measurable γ)
      (directedAcceptance_le_one γ) (v n)
  have hfinite (n : ℕ) : (∑ k ∈ Finset.range n, e k Set.univ) + v n Set.univ = a Set.univ := by
    induction n with
    | zero => simp [v,arrivalsIter]
    | succ n ih =>
      rw [Finset.sum_range_succ,add_assoc,hsplit,ih]
  have hv : Tendsto (fun n => v n Set.univ) atTop (nhds 0) := (directed_visits_occupation γ).2
  have hl := (ENNReal.tendsto_nat_tsum (fun n => e n Set.univ)).add hv
  simp only [add_zero] at hl
  have he : (fun n => (∑ k ∈ Finset.range n, e k Set.univ) + v n Set.univ) =
      (fun _ : ℕ => a Set.univ) := funext hfinite
  rw [he] at hl
  change (Measure.sum e) Set.univ = a Set.univ
  rw [Measure.sum_apply _ MeasurableSet.univ]
  exact tendsto_nhds_unique hl tendsto_const_nhds

#print axioms directed_exits_full_mass

#print axioms directed_edges_occupation
#print axioms directed_exits_occupation

end DirectedFlow

#print axioms directed_visits_occupation
end InvariantsUniversality.Transport.SharpRepair

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators MeasureTheory ProbabilityTheory
namespace InvariantsUniversality.Transport.SharpRepair

variable {Z : Type*} [MeasurableSpace Z]

/-- Nested records of the actual vertices of a finite path with n edges. -/
@[expose] def TraceHistory (Z : Type*) : ℕ → Type _
  | 0 => Z
  | n + 1 => TraceHistory Z n × Z

@[expose, instance_reducible] def traceHistorySpace : (n : ℕ) → MeasurableSpace (TraceHistory Z n)
  | 0 => ‹MeasurableSpace Z›
  | n + 1 => @Prod.instMeasurableSpace (TraceHistory Z n) Z (traceHistorySpace n) ‹MeasurableSpace Z›

attribute [instance] traceHistorySpace

@[expose] def traceFirst : (n : ℕ) → TraceHistory Z n → Z
  | 0 => id
  | n + 1 => fun p => traceFirst n p.1

@[expose] def traceLast : (n : ℕ) → TraceHistory Z n → Z
  | 0 => id
  | _ + 1 => Prod.snd

theorem measurable_traceFirst (n : ℕ) : Measurable (traceFirst (Z:=Z) n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih => exact ih.comp measurable_fst

theorem measurable_traceLast (n : ℕ) : Measurable (traceLast (Z:=Z) n) := by
  cases n
  · exact measurable_id
  · exact measurable_snd

theorem map_withDensity_comp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (f : A → B) (hf : Measurable f) (h : B → ℝ≥0∞) (hh : Measurable h) :
    (μ.withDensity (h ∘ f)).map f = (μ.map f).withDensity h := by
  ext s hs
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs,
    setLIntegral_map hs hh hf]
  rfl

theorem withDensity_le_self_of_bounded {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (h : A → ℝ≥0∞) (hh : ∀ x, h x ≤ 1) : μ.withDensity h ≤ μ := by
  calc _ ≤ μ.withDensity 1 := withDensity_mono (ae_of_all _ hh)
       _ = μ := withDensity_one

/-- Advance the actual joined record with the disintegrated transition
from its last vertex. The entire old record remains the first component. -/
noncomputable def traceAdvance (κ : Kernel Z Z) (n : ℕ)
    (μ : Measure (TraceHistory Z n)) : Measure (TraceHistory Z (n + 1)) :=
  μ ⊗ₘ κ.comap (traceLast n) (measurable_traceLast n)

private theorem traceAdvance_last (κ : Kernel Z Z) [IsMarkovKernel κ] (n : ℕ)
    (μ : Measure (TraceHistory Z n)) [IsFiniteMeasure μ] :
    (traceAdvance κ n μ).map (traceLast (n+1)) = κ ∘ₘ (μ.map (traceLast n)) := by
  let K := κ.comap (traceLast n) (measurable_traceLast n)
  change (μ ⊗ₘ K).snd = _
  rw [Measure.snd_compProd,Measure.bind_map (measurable_traceLast n).aemeasurable κ.aemeasurable]
  rfl

private theorem traceAdvance_first (κ : Kernel Z Z) [IsMarkovKernel κ] (n : ℕ)
    (μ : Measure (TraceHistory Z n)) [IsFiniteMeasure μ] :
    (traceAdvance κ n μ).map (traceFirst (n+1)) = μ.map (traceFirst n) := by
  let K := κ.comap (traceLast n) (measurable_traceLast n)
  change (μ ⊗ₘ K).map (traceFirst n ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_traceFirst n) measurable_fst]
  change ((μ ⊗ₘ K).fst).map (traceFirst n) = _
  rw [Measure.fst_compProd]

noncomputable def traceLive (κ : Kernel Z Z) (h : Z → ℝ≥0∞) (a : Measure Z) :
    (n : ℕ) → Measure (TraceHistory Z n)
  | 0 => a
  | n+1 => (traceAdvance κ n (traceLive κ h a n)).withDensity (h ∘ traceLast (n+1))

noncomputable def traceExit (κ : Kernel Z Z) (h : Z → ℝ≥0∞) (a : Measure Z) (n : ℕ) :
    Measure (TraceHistory Z (n+1)) :=
  (traceAdvance κ n (traceLive κ h a n)).withDensity ((fun z => 1 - h z) ∘ traceLast (n+1))

private theorem traceLive_finite (κ : Kernel Z Z) [IsMarkovKernel κ]
    (h : Z → ℝ≥0∞) (hLe : ∀ z, h z ≤ 1) (a : Measure Z) [IsFiniteMeasure a] (n : ℕ) :
    IsFiniteMeasure (traceLive κ h a n) := by
  induction n with
  | zero => exact ‹IsFiniteMeasure a›
  | succ n ih =>
    have : IsFiniteMeasure (traceLive κ h a n) := ih
    have hFinite : IsFiniteMeasure (traceAdvance κ n (traceLive κ h a n)) := by
      constructor
      let K := κ.comap (traceLast n) (measurable_traceLast n)
      change (traceLive κ h a n ⊗ₘ K) Set.univ < ∞
      have he : (traceLive κ h a n ⊗ₘ K).fst Set.univ =
          (traceLive κ h a n ⊗ₘ K) Set.univ := by
        rw [Measure.fst_apply MeasurableSet.univ]
        simp
      rw [← he,Measure.fst_compProd]
      exact ih.measure_univ_lt_top
    exact isFiniteMeasure_of_le _ (withDensity_le_self_of_bounded _ _ (fun z => hLe (traceLast (n+1) z)))

theorem traceLive_last (κ : Kernel Z Z) [IsMarkovKernel κ] (h : Z → ℝ≥0∞)
    (hMe : Measurable h) (hLe : ∀ z, h z ≤ 1) (a : Measure Z) [IsFiniteMeasure a] (n : ℕ) :
    (traceLive κ h a n).map (traceLast n) = arrivalsIter κ h a n := by
  induction n with
  | zero => exact Measure.map_id
  | succ n ih =>
    have := traceLive_finite κ h hLe a n
    change ((traceAdvance κ n (traceLive κ h a n)).withDensity (h ∘ traceLast (n+1))).map
      (traceLast (n+1)) = keepArrival κ h (arrivalsIter κ h a n)
    rw [map_withDensity_comp _ _ (measurable_traceLast _) _ hMe,traceAdvance_last,ih,keepArrival]

theorem traceExit_last (κ : Kernel Z Z) [IsMarkovKernel κ] (h : Z → ℝ≥0∞)
    (hMe : Measurable h) (hLe : ∀ z, h z ≤ 1) (a : Measure Z) [IsFiniteMeasure a] (n : ℕ) :
    (traceExit κ h a n).map (traceLast (n+1)) =
      keepArrival κ (fun z => 1 - h z) (arrivalsIter κ h a n) := by
  have := traceLive_finite κ h hLe a n
  let q (z : Z) : ℝ≥0∞ := 1 - h z
  have hq : Measurable q := measurable_const.sub hMe
  change ((traceAdvance κ n (traceLive κ h a n)).withDensity (q ∘ traceLast (n+1))).map
    (traceLast (n+1)) = keepArrival κ q (arrivalsIter κ h a n)
  rw [map_withDensity_comp _ _ (measurable_traceLast _) q hq,
    traceAdvance_last,traceLive_last κ h hMe hLe a n,keepArrival]

private theorem traceAdvance_partition (κ : Kernel Z Z) (h : Z → ℝ≥0∞)
    (hMe : Measurable h) (hLe : ∀ z, h z ≤ 1) (a : Measure Z) (n : ℕ) :
    traceExit κ h a n + traceLive κ h a (n+1) = traceAdvance κ n (traceLive κ h a n) := by
  change (traceAdvance κ n (traceLive κ h a n)).withDensity ((fun z => 1 - h z) ∘ traceLast (n+1)) +
      (traceAdvance κ n (traceLive κ h a n)).withDensity (h ∘ traceLast (n+1)) = _
  let q (z : Z) : ℝ≥0∞ := 1 - h z
  have hq : Measurable q := measurable_const.sub hMe
  change (traceAdvance κ n (traceLive κ h a n)).withDensity (q ∘ traceLast (n+1)) +
      (traceAdvance κ n (traceLive κ h a n)).withDensity (h ∘ traceLast (n+1)) = _
  rw [← withDensity_add_left ((show Measurable q from hq).comp (measurable_traceLast (n+1)))
    (h ∘ traceLast (n+1))]
  have he : (q ∘ traceLast (n+1)) + (h ∘ traceLast (n+1)) = 1 := by
    funext z
    exact tsub_add_cancel_of_le (hLe (traceLast (n+1) z))
  rw [he,withDensity_one]

private theorem traceExit_live_first (κ : Kernel Z Z) [IsMarkovKernel κ]
    (h : Z → ℝ≥0∞) (hMe : Measurable h) (hLe : ∀ z, h z ≤ 1)
    (a : Measure Z) [IsFiniteMeasure a] (n : ℕ) :
    (traceExit κ h a n).map (traceFirst (n+1)) +
      (traceLive κ h a (n+1)).map (traceFirst (n+1)) =
      (traceLive κ h a n).map (traceFirst n) := by
  have := traceLive_finite κ h hLe a n
  rw [← Measure.map_add _ _ (measurable_traceFirst _),traceAdvance_partition κ h hMe hLe a n,
    traceAdvance_first]

/-- The law of (first,last) obtained by storing the full finite history,
then reading its two endpoints. No endpoint independence is assumed. -/
noncomputable def traceEndpointLaw (κ : Kernel Z Z) (h : Z → ℝ≥0∞) (a : Measure Z) :
    Measure (Z × Z) :=
  Measure.sum (fun n => (traceExit κ h a n).map (fun z => (traceFirst (n+1) z,traceLast (n+1) z)))

private theorem traceEndpoint_marginals (κ : Kernel Z Z) (h : Z → ℝ≥0∞) (a : Measure Z) :
    (traceEndpointLaw κ h a).fst =
       Measure.sum (fun n => (traceExit κ h a n).map (traceFirst (n+1))) ∧
    (traceEndpointLaw κ h a).snd =
       Measure.sum (fun n => (traceExit κ h a n).map (traceLast (n+1))) := by
  constructor
  · change (traceEndpointLaw κ h a).map Prod.fst = _
    rw [traceEndpointLaw,Measure.map_sum measurable_fst.aemeasurable]
    congr 1
    funext n
    rw [Measure.map_map measurable_fst ((measurable_traceFirst _).prodMk (measurable_traceLast _))]
    rfl
  · change (traceEndpointLaw κ h a).map Prod.snd = _
    rw [traceEndpointLaw,Measure.map_sum measurable_snd.aemeasurable]
    congr 1
    funext n
    rw [Measure.map_map measurable_snd ((measurable_traceFirst _).prodMk (measurable_traceLast _))]
    rfl

/-- Exact first-vertex distribution after summing all finite exit lengths. -/
theorem traceEndpoint_fst (κ : Kernel Z Z) [IsMarkovKernel κ] (h : Z → ℝ≥0∞)
    (hMe : Measurable h) (hLe : ∀ z, h z ≤ 1) (a : Measure Z) [IsFiniteMeasure a]
    (hTail : Tendsto (fun n => arrivalsIter κ h a n Set.univ) atTop (nhds 0)) :
    (traceEndpointLaw κ h a).fst = a := by
  rw [(traceEndpoint_marginals κ h a).1]
  let l (n : ℕ) := (traceLive κ h a n).map (traceFirst n)
  let e (n : ℕ) := (traceExit κ h a n).map (traceFirst (n+1))
  ext s hs
  have hFinite (n : ℕ) : (∑ k ∈ Finset.range n, e k s) + l n s = a s := by
    induction n with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty,zero_add]
      change a.map id s = a s
      rw [Measure.map_id]
    | succ n ih =>
      have hstep := congrArg (fun m : Measure Z => m s) (traceExit_live_first κ h hMe hLe a n)
      change (e n + l (n+1)) s = l n s at hstep
      rw [Measure.add_apply] at hstep
      rw [Finset.sum_range_succ,add_assoc,hstep,ih]
  have hLast (n : ℕ) : l n Set.univ = arrivalsIter κ h a n Set.univ := by
    have he := congrArg (fun m : Measure Z => m Set.univ) (traceLive_last κ h hMe hLe a n)
    rw [Measure.map_apply (measurable_traceLast n) MeasurableSet.univ,Set.preimage_univ] at he
    change ((traceLive κ h a n).map (traceFirst n)) Set.univ = _
    rw [Measure.map_apply (measurable_traceFirst n) MeasurableSet.univ,Set.preimage_univ,he]
  have hZero : Tendsto (fun n => l n s) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTail
      (fun _ => zero_le) ?_
    intro n
    exact (measure_mono (Set.subset_univ s)).trans_eq (hLast n)
  have hlim := (ENNReal.tendsto_nat_tsum (fun n => e n s)).add hZero
  simp only [add_zero] at hlim
  have hc : (fun n => (∑ k ∈ Finset.range n, e k s) + l n s) = fun _ : ℕ => a s := funext hFinite
  rw [hc] at hlim
  rw [Measure.sum_apply _ hs]
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- The actual joint law of first and last vertices at termination,
with exact initial distribution and terminal residual bound. -/
theorem directed_physical_ending (γ : Measure (Z × Z)) [StandardBorelSpace Z]
    [Nonempty Z] [IsFiniteMeasure γ] :
    let law := traceEndpointLaw γ.condKernel (directedAcceptance γ) (γ.fst - directedCommon γ)
    law.fst = γ.fst - directedCommon γ ∧ law.snd ≤ γ.snd - directedCommon γ := by
  let h := directedAcceptance γ
  let a := γ.fst - directedCommon γ
  have hMe := directedAcceptance_measurable γ
  have hLe := directedAcceptance_le_one γ
  have hTail := (directed_visits_occupation γ).2
  refine ⟨traceEndpoint_fst γ.condKernel h hMe hLe a hTail,?_⟩
  change (traceEndpointLaw γ.condKernel h a).snd ≤ _
  rw [(traceEndpoint_marginals γ.condKernel h a).2]
  simp_rw [traceExit_last γ.condKernel h hMe hLe a]
  exact directed_exits_occupation γ

/-- Forget the last k actual vertices without recomputing the older record. -/
@[expose] def tracePrefix (m : ℕ) : (k : ℕ) → TraceHistory Z (m+k) → TraceHistory Z m
  | 0 => id
  | k+1 => tracePrefix m k ∘ Prod.fst

theorem measurable_tracePrefix (m k : ℕ) : Measurable (tracePrefix (Z:=Z) m k) := by
  induction k with
  | zero => exact measurable_id
  | succ k ih => exact ih.comp measurable_fst

private theorem traceAdvance_project (κ : Kernel Z Z) [IsMarkovKernel κ] (n : ℕ)
    (μ : Measure (TraceHistory Z n)) [IsFiniteMeasure μ] :
    (traceAdvance κ n μ).map (Prod.fst : TraceHistory Z (n+1) → TraceHistory Z n) = μ := by
  exact Measure.fst_compProd _ _

private theorem traceExit_live_prefix (κ : Kernel Z Z) [IsMarkovKernel κ]
    (h : Z → ℝ≥0∞) (hMe : Measurable h) (hLe : ∀ z, h z ≤ 1) (a : Measure Z)
    [IsFiniteMeasure a] (m k : ℕ) :
    (traceExit κ h a (m+k)).map (tracePrefix m (k+1)) +
        (traceLive κ h a (m+(k+1))).map (tracePrefix m (k+1)) =
      (traceLive κ h a (m+k)).map (tracePrefix m k) := by
  have := traceLive_finite κ h hLe a (m+k)
  rw [← Measure.map_add _ _ (measurable_tracePrefix _ _)]
  have he : traceExit κ h a (m+k) + traceLive κ h a (m+(k+1)) =
      traceAdvance κ (m+k) (traceLive κ h a (m+k)) := traceAdvance_partition κ h hMe hLe a _
  rw [he]
  let μ := traceLive κ h a (m+k)
  let K := κ.comap (traceLast (m+k)) (measurable_traceLast (m+k))
  have : IsFiniteMeasure μ := traceLive_finite κ h hLe a (m+k)
  change (μ ⊗ₘ K).map (tracePrefix m k ∘ Prod.fst) = μ.map (tracePrefix m k)
  rw [← Measure.map_map (measurable_tracePrefix _ _) measurable_fst]
  change ((μ ⊗ₘ K).fst).map (tracePrefix m k) = μ.map (tracePrefix m k)
  rw [Measure.fst_compProd]

/-- Reconstruction of the entire length-m live history from absolute
projections of all later exits, not just its first or last endpoint. -/
theorem traceExit_prefix_complete (κ : Kernel Z Z) [IsMarkovKernel κ]
    (h : Z → ℝ≥0∞) (hMe : Measurable h) (hLe : ∀ z, h z ≤ 1) (a : Measure Z)
    [IsFiniteMeasure a] (hTail : Tendsto (fun n => arrivalsIter κ h a n Set.univ) atTop (nhds 0))
    (m : ℕ) :
    Measure.sum (fun k => (traceExit κ h a (m+k)).map (tracePrefix m (k+1))) = traceLive κ h a m := by
  let l (k : ℕ) := (traceLive κ h a (m+k)).map (tracePrefix m k)
  let e (k : ℕ) := (traceExit κ h a (m+k)).map (tracePrefix m (k+1))
  ext s hs
  have hFinite (n : ℕ) : (∑ k ∈ Finset.range n, e k s) + l n s = traceLive κ h a m s := by
    induction n with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty,zero_add]
      change (traceLive κ h a m).map id s = _
      rw [Measure.map_id]
    | succ n ih =>
      have hh := congrArg (fun w : Measure (TraceHistory Z m) => w s)
        (traceExit_live_prefix κ h hMe hLe a m n)
      change (e n + l (n+1)) s = l n s at hh
      rw [Measure.add_apply] at hh
      rw [Finset.sum_range_succ,add_assoc,hh,ih]
  have hu (k : ℕ) : l k Set.univ = arrivalsIter κ h a (m+k) Set.univ := by
    have he := congrArg (fun w : Measure Z => w Set.univ) (traceLive_last κ h hMe hLe a (m+k))
    rw [Measure.map_apply (measurable_traceLast _) MeasurableSet.univ,Set.preimage_univ] at he
    change ((traceLive κ h a (m+k)).map (tracePrefix m k)) Set.univ = _
    rw [Measure.map_apply (measurable_tracePrefix _ _) MeasurableSet.univ,Set.preimage_univ,he]
  have ht := hTail.comp (tendsto_add_atTop_nat m)
  have ht' : Tendsto (fun k => arrivalsIter κ h a (m+k) Set.univ) atTop (nhds 0) := by
    simpa [Function.comp_def,Nat.add_comm m] using ht
  have hz : Tendsto (fun k => l k s) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht' (fun _ => zero_le) ?_
    exact fun k => (measure_mono (Set.subset_univ s)).trans_eq (hu k)
  have hlim := (ENNReal.tendsto_nat_tsum (fun k => e k s)).add hz
  simp only [add_zero] at hlim
  have hc : (fun n => (∑ k ∈ Finset.range n, e k s) + l n s) =
      fun _ : ℕ => traceLive κ h a m s := funext hFinite
  rw [hc] at hlim
  rw [Measure.sum_apply _ hs]
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- The pre-acceptance edge record equals the immediate exits plus the
past record of all later exits. This is the exact edge-accounting identity. -/
theorem traceExit_prefix_attempt_complete (κ : Kernel Z Z) [IsMarkovKernel κ]
    (h : Z → ℝ≥0∞) (hMe : Measurable h) (hLe : ∀ z, h z ≤ 1) (a : Measure Z)
    [IsFiniteMeasure a] (hTail : Tendsto (fun n => arrivalsIter κ h a n Set.univ) atTop (nhds 0))
    (m : ℕ) :
    traceExit κ h a m +
        Measure.sum (fun k => (traceExit κ h a ((m+1)+k)).map (tracePrefix (m+1) (k+1))) =
      traceAdvance κ m (traceLive κ h a m) := by
  rw [traceExit_prefix_complete κ h hMe hLe a hTail (m+1),traceAdvance_partition κ h hMe hLe a m]

def traceEdgeRead (n : ℕ) (w : TraceHistory Z (n+1)) : Z × Z :=
  (traceLast n w.1,w.2)

theorem measurable_traceEdgeRead (n : ℕ) : Measurable (traceEdgeRead (Z:=Z) n) :=
  ((measurable_traceLast n).comp measurable_fst).prodMk measurable_snd

theorem traceAdvance_edge_read (κ : Kernel Z Z) [IsMarkovKernel κ] (n : ℕ)
    (μ : Measure (TraceHistory Z n)) [IsFiniteMeasure μ] :
    (traceAdvance κ n μ).map (traceEdgeRead n) = (μ.map (traceLast n)) ⊗ₘ κ := by
  ext s hs
  rw [Measure.map_apply (measurable_traceEdgeRead n) hs]
  let K := κ.comap (traceLast n) (measurable_traceLast n)
  let f (z : TraceHistory Z n × Z) : Z × Z := (traceLast n z.1,z.2)
  have hf : Measurable f := ((measurable_traceLast n).comp measurable_fst).prodMk measurable_snd
  change (μ ⊗ₘ K) (f ⁻¹' s) = _
  rw [Measure.compProd_apply (hf hs),Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (measurable_traceLast n)]
  rfl

/-- Countable occupancy of actual histories, read at one marked
edge in each of their prefixes, is the original traversed edge law. -/
theorem directed_history_edge_at_position (γ : Measure (Z × Z)) [StandardBorelSpace Z]
    [Nonempty Z] [IsFiniteMeasure γ] (m : ℕ) :
    let h := directedAcceptance γ
    let a := γ.fst - directedCommon γ
    let v := arrivalsIter γ.condKernel h a
    ((traceExit γ.condKernel h a m).map (traceEdgeRead m) +
      Measure.sum (fun k => ((traceExit γ.condKernel h a ((m+1)+k)).map
        (tracePrefix (m+1) (k+1))).map (traceEdgeRead m))) = v m ⊗ₘ γ.condKernel := by
  let h := directedAcceptance γ
  let a := γ.fst - directedCommon γ
  have hMe := directedAcceptance_measurable γ
  have hLe := directedAcceptance_le_one γ
  have hTail := (directed_visits_occupation γ).2
  have := traceLive_finite γ.condKernel h hLe a m
  change (traceExit γ.condKernel h a m).map (traceEdgeRead m) +
      Measure.sum (fun k => ((traceExit γ.condKernel h a ((m+1)+k)).map
        (tracePrefix (m+1) (k+1))).map (traceEdgeRead m)) = arrivalsIter γ.condKernel h a m ⊗ₘ γ.condKernel
  rw [← Measure.map_sum (measurable_traceEdgeRead m).aemeasurable,
    ← Measure.map_add _ _ (measurable_traceEdgeRead m),
    traceExit_prefix_attempt_complete γ.condKernel h hMe hLe a hTail m,
    traceAdvance_edge_read,traceLive_last γ.condKernel h hMe hLe a m]

section DirectedCut

variable [StandardBorelSpace Z] [Nonempty Z]

noncomputable def directedEndpointMeasure (γ : Measure (Z × Z)) [IsFiniteMeasure γ] : Measure (Z × Z) :=
  traceEndpointLaw γ.condKernel (directedAcceptance γ) (γ.fst - directedCommon γ)

theorem directedEndpointMeasure_finite (γ : Measure (Z × Z)) [IsFiniteMeasure γ] :
    IsFiniteMeasure (directedEndpointMeasure γ) := by
  constructor
  have he : (directedEndpointMeasure γ).fst = γ.fst - directedCommon γ := (directed_physical_ending γ).1
  rw [← Measure.fst_univ,he]
  exact measure_lt_top _ _

/-- For any measurable set of vertices, the actual terminating histories
crossing its cut have enough mass to cover the initial net outflow. -/
theorem directed_cut_gain (γ : Measure (Z × Z)) [IsFiniteMeasure γ]
    (L : Set Z) (hL : MeasurableSet L) :
    γ.fst L - γ.snd L ≤ (directedEndpointMeasure γ) (L ×ˢ Lᶜ) := by
  let c := directedCommon γ
  let η := directedEndpointMeasure γ
  have hL' : η.fst = γ.fst - c := (directed_physical_ending γ).1
  have hR' : η.snd ≤ γ.snd - c := (directed_physical_ending γ).2
  have hc₁ : c ≤ γ.fst := inf_le_left
  have hc₂ : c ≤ γ.snd := inf_le_right
  have : IsFiniteMeasure c := isFiniteMeasure_of_le _ hc₂
  have hcancel : (γ.fst - c) L - (γ.snd - c) L = γ.fst L - γ.snd L := by
    rw [Measure.sub_apply hL hc₁,Measure.sub_apply hL hc₂]
    calc
      _ = ((γ.fst L - c L) + c L) - ((γ.snd L - c L) + c L) :=
        (ENNReal.add_sub_add_eq_sub_right (measure_ne_top c L)).symm
      _ = _ := by rw [tsub_add_cancel_of_le (hc₁ L),tsub_add_cancel_of_le (hc₂ L)]
  have hprod : (Prod.fst ⁻¹' L) \ (Prod.snd ⁻¹' L) = L ×ˢ Lᶜ := by
    ext z
    rfl
  calc
    _ = (γ.fst - c) L - (γ.snd - c) L := hcancel.symm
    _ ≤ η.fst L - η.snd L := by rw [hL']; exact tsub_le_tsub_left (hR' L) _
    _ = η (Prod.fst ⁻¹' L) - η (Prod.snd ⁻¹' L) := by rw [Measure.fst_apply hL,Measure.snd_apply hL]
    _ ≤ η (L ×ˢ Lᶜ) := hprod ▸ le_measure_sdiff
      (μ:=η) (s₁:=Prod.fst ⁻¹' L) (s₂:=Prod.snd ⁻¹' L)

private theorem submeasure_scale_restrict_le {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (s : Set A) (r : ℝ≥0∞) (hr : r ≤ 1) : r • μ.restrict s ≤ μ := by
  apply Measure.le_iff.mpr
  intro t _
  rw [Measure.smul_apply,smul_eq_mul]
  calc
    _ ≤ 1 * μ.restrict s t := by gcongr
    _ ≤ μ t := by simpa only [one_mul] using Measure.restrict_le_self t

/-- Calibrate a physical restriction of the actual finite-history family
to any mass no larger than its terminating crossings. -/
theorem directed_cut_history_calibration (γ : Measure (Z × Z)) [IsFiniteMeasure γ]
    (L : Set Z) (hL : MeasurableSet L) :
    let h := directedAcceptance γ
    let a := γ.fst - directedCommon γ
    let cut (n : ℕ) := (fun z : TraceHistory Z (n+1) => (traceFirst (n+1) z,traceLast (n+1) z)) ⁻¹'
      (L ×ˢ Lᶜ)
    ∀ d : ℝ≥0∞, d ≤ (directedEndpointMeasure γ) (L ×ˢ Lᶜ) →
      ∃ η : (n : ℕ) → Measure (TraceHistory Z (n+1)),
        (∑' n, η n Set.univ) = d ∧
        ∀ n, η n ≤ traceExit γ.condKernel h a n ∧ η n (cut n)ᶜ = 0 := by
  intro h a cut d hd
  let m := (directedEndpointMeasure γ) (L ×ˢ Lᶜ)
  have hcut (n : ℕ) : MeasurableSet (cut n) :=
    ((measurable_traceFirst _).prodMk (measurable_traceLast _)) (hL.prod hL.compl)
  have hm : (∑' n, traceExit γ.condKernel h a n (cut n)) = m := by
    change _ = traceEndpointLaw γ.condKernel h a (L ×ˢ Lᶜ)
    rw [traceEndpointLaw,Measure.sum_apply _ (hL.prod hL.compl)]
    exact tsum_congr (fun n => (Measure.map_apply ((measurable_traceFirst _).prodMk
      (measurable_traceLast _)) (hL.prod hL.compl)).symm)
  have := directedEndpointMeasure_finite γ
  have hFin : m ≠ ∞ := measure_ne_top _ _
  change d ≤ m at hd
  by_cases hzero : d = 0
  · subst d
    exact ⟨fun _ => 0,by simp,fun n => ⟨Measure.zero_le _,by simp⟩⟩
  · have hpos : m ≠ 0 := fun he => hzero (nonpos_iff_eq_zero.mp (he ▸ hd))
    let r := d / m
    have hr : r ≤ 1 := (ENNReal.div_le_div_right hd m).trans_eq (ENNReal.div_self hpos hFin)
    let T (n : ℕ) := r • (traceExit γ.condKernel h a n).restrict (cut n)
    refine ⟨T,?_,fun n => ⟨submeasure_scale_restrict_le _ _ _ hr,?_⟩⟩
    · simp only [T,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
      rw [ENNReal.tsum_mul_left,hm]
      exact ENNReal.div_mul_cancel hpos hFin
    · change (r • (traceExit γ.condKernel h a n).restrict (cut n)) (cut n)ᶜ = 0
      rw [Measure.smul_apply,Measure.restrict_apply (hcut n).compl,Set.compl_inter_self,
        measure_empty,smul_zero]

end DirectedCut

section Bipartite
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]

/-- The two physical sorts are embedded in the standard Borel product;
the unused coordinates are fixed defaults and never read. -/
abbrev TaggedNode (X Y : Type*) := Bool × X × Y

def leftTag (X Y : Type*) : Set (TaggedNode X Y) := {z | z.1 = false}

omit [StandardBorelSpace X] [StandardBorelSpace Y] in
theorem measurable_leftTag : MeasurableSet (leftTag X Y) :=
  measurable_fst (measurableSet_singleton false)

def forwardTag (x₀ : X) (y₀ : Y) (z : X × Y) : TaggedNode X Y × TaggedNode X Y :=
  ((false,z.1,y₀),(true,x₀,z.2))

def reverseTag (x₀ : X) (y₀ : Y) (z : X × Y) : TaggedNode X Y × TaggedNode X Y :=
  ((true,x₀,z.2),(false,z.1,y₀))

omit [StandardBorelSpace X] [StandardBorelSpace Y] in
theorem measurable_forwardTag (x₀ : X) (y₀ : Y) : Measurable (forwardTag x₀ y₀) :=
  (measurable_const.prodMk (measurable_fst.prodMk measurable_const)).prodMk
    (measurable_const.prodMk (measurable_const.prodMk measurable_snd))

omit [StandardBorelSpace X] [StandardBorelSpace Y] in
theorem measurable_reverseTag (x₀ : X) (y₀ : Y) : Measurable (reverseTag x₀ y₀) :=
  (measurable_const.prodMk (measurable_const.prodMk measurable_snd)).prodMk
    (measurable_const.prodMk (measurable_fst.prodMk measurable_const))

noncomputable def directedBipartiteFlow (x₀ : X) (y₀ : Y) (σ π : Measure (X × Y)) :
    Measure (TaggedNode X Y × TaggedNode X Y) :=
  σ.map (forwardTag x₀ y₀) + π.map (reverseTag x₀ y₀)

instance directedBipartiteFlow_finite (x₀ : X) (y₀ : Y) (σ π : Measure (X × Y))
    [IsFiniteMeasure σ] [IsFiniteMeasure π] : IsFiniteMeasure (directedBipartiteFlow x₀ y₀ σ π) := by
  unfold directedBipartiteFlow
  infer_instance

omit [StandardBorelSpace X] [StandardBorelSpace Y] in
theorem directedBipartiteFlow_left_balances (x₀ : X) (y₀ : Y) (σ π : Measure (X × Y)) :
    (directedBipartiteFlow x₀ y₀ σ π).fst (leftTag X Y) = σ Set.univ ∧
    (directedBipartiteFlow x₀ y₀ σ π).snd (leftTag X Y) = π Set.univ := by
  have hL := measurable_leftTag (X:=X) (Y:=Y)
  have hF := measurable_forwardTag x₀ y₀
  have hR := measurable_reverseTag x₀ y₀
  constructor
  · rw [Measure.fst_apply hL,directedBipartiteFlow,Measure.add_apply,
      Measure.map_apply hF (measurable_fst hL),Measure.map_apply hR (measurable_fst hL)]
    have hf : forwardTag x₀ y₀ ⁻¹' (Prod.fst ⁻¹' leftTag X Y) = Set.univ := by
      ext z
      simp [leftTag,forwardTag]
    have hr : reverseTag x₀ y₀ ⁻¹' (Prod.fst ⁻¹' leftTag X Y) = ∅ := by
      ext z
      simp [leftTag,reverseTag]
    rw [hf,hr,measure_empty,add_zero]
  · rw [Measure.snd_apply hL,directedBipartiteFlow,Measure.add_apply,
      Measure.map_apply hF (measurable_snd hL),Measure.map_apply hR (measurable_snd hL)]
    have hf : forwardTag x₀ y₀ ⁻¹' (Prod.snd ⁻¹' leftTag X Y) = ∅ := by
      ext z
      simp [leftTag,forwardTag]
    have hr : reverseTag x₀ y₀ ⁻¹' (Prod.snd ⁻¹' leftTag X Y) = Set.univ := by
      ext z
      simp [leftTag,reverseTag]
    rw [hf,hr,measure_empty,zero_add]

variable [Nonempty X] [Nonempty Y]

set_option maxHeartbeats 750000 in
/-- A physically selected family of terminating histories from the
left side to the right side, of exact mass |σ|-|π|. Only histories of
the original disintegrated directed flow are selected. -/
theorem directed_bipartite_calibrated_histories (x₀ : X) (y₀ : Y)
    (σ π : Measure (X × Y)) [IsFiniteMeasure σ] [IsFiniteMeasure π] :
    let γ := directedBipartiteFlow x₀ y₀ σ π
    let h := directedAcceptance γ
    let a := γ.fst - directedCommon γ
    let cut (n : ℕ) := (fun z : TraceHistory (TaggedNode X Y) (n+1) =>
      (traceFirst (n+1) z,traceLast (n+1) z)) ⁻¹' (leftTag X Y ×ˢ (leftTag X Y)ᶜ)
    ∃ η : (n : ℕ) → Measure (TraceHistory (TaggedNode X Y) (n+1)),
      (∑' n, η n Set.univ) = σ Set.univ - π Set.univ ∧
      ∀ n, η n ≤ traceExit γ.condKernel h a n ∧ η n (cut n)ᶜ = 0 := by
  let γ := directedBipartiteFlow x₀ y₀ σ π
  let L := leftTag X Y
  let hL : MeasurableSet L := measurable_leftTag
  have hN := directed_cut_gain γ L hL
  obtain ⟨hF,hS⟩ := directedBipartiteFlow_left_balances x₀ y₀ σ π
  change γ.fst L = _ at hF
  change γ.snd L = _ at hS
  rw [hF,hS] at hN
  exact directed_cut_history_calibration γ L hL _ hN

end Bipartite

section PhysicalSupport

/-- Every actual successive edge in the path lies in A. -/
def traceSupported (A : Set (Z × Z)) : (n : ℕ) → TraceHistory Z n → Prop
  | 0 => fun _ => True
  | n+1 => fun w => traceSupported A n w.1 ∧ traceEdgeRead n w ∈ A

theorem directed_advance_supported {A : Set (Z × Z)} [StandardBorelSpace Z] [Nonempty Z]
    (γ : Measure (Z × Z)) [IsFiniteMeasure γ] (hA : ∀ᵐ w ∂γ, w ∈ A) (n : ℕ) :
    let a := γ.fst - directedCommon γ
    let h := directedAcceptance γ
    ∀ᵐ w ∂traceAdvance γ.condKernel n (traceLive γ.condKernel h a n),
      traceEdgeRead n w ∈ A := by
  let a := γ.fst - directedCommon γ
  let h := directedAcceptance γ
  let v := arrivalsIter γ.condKernel h a
  have hMe := directedAcceptance_measurable γ
  have hLe := directedAcceptance_le_one γ
  have := traceLive_finite γ.condKernel h hLe a n
  have hM : (traceAdvance γ.condKernel n (traceLive γ.condKernel h a n)).map (traceEdgeRead n) =
      v n ⊗ₘ γ.condKernel := by
    rw [traceAdvance_edge_read,traceLive_last γ.condKernel h hMe hLe a n]
  have hOcc : Measure.sum (fun j => v j ⊗ₘ γ.condKernel) ≤ γ := directed_edges_occupation γ
  have hBound : v n ⊗ₘ γ.condKernel ≤ γ := by
    apply Measure.le_iff.mpr
    intro s hs
    have hm := hOcc s
    rw [Measure.sum_apply _ hs] at hm
    exact (ENNReal.le_tsum n).trans hm
  apply ae_of_ae_map (measurable_traceEdgeRead n).aemeasurable
  rw [hM]
  exact hA.filter_mono (Measure.absolutelyContinuous_of_le hBound).ae_le

/-- Supportedness is maintained along the stored history before it is
partitioned into exits and continuing records. -/
theorem directed_histories_supported {A : Set (Z × Z)} [StandardBorelSpace Z] [Nonempty Z]
    (γ : Measure (Z × Z)) [IsFiniteMeasure γ] (hA : ∀ᵐ w ∂γ, w ∈ A) (n : ℕ) :
    let a := γ.fst - directedCommon γ
    let h := directedAcceptance γ
    (∀ᵐ w ∂traceLive γ.condKernel h a n, traceSupported A n w) ∧
    (∀ᵐ w ∂traceAdvance γ.condKernel n (traceLive γ.condKernel h a n),
      traceSupported A (n+1) w) := by
  let a := γ.fst - directedCommon γ
  let h := directedAcceptance γ
  have hLe := directedAcceptance_le_one γ
  change (∀ᵐ w ∂traceLive γ.condKernel h a n, traceSupported A n w) ∧
    (∀ᵐ w ∂traceAdvance γ.condKernel n (traceLive γ.condKernel h a n), traceSupported A (n+1) w)
  induction n with
  | zero =>
    refine ⟨ae_of_all _ (fun _ => trivial),?_⟩
    exact (directed_advance_supported γ hA 0).mono (fun _ he => ⟨trivial,he⟩)
  | succ n ih =>
    have hprev : ∀ᵐ w ∂traceLive γ.condKernel h a (n+1), traceSupported A (n+1) w :=
      ih.2.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    have := traceLive_finite γ.condKernel h hLe a (n+1)
    refine ⟨hprev,?_⟩
    have hpast : ∀ᵐ w ∂traceAdvance γ.condKernel (n+1) (traceLive γ.condKernel h a (n+1)),
        traceSupported A (n+1) w.1 := by
      apply ae_of_ae_map measurable_fst.aemeasurable
      rw [traceAdvance_project]
      exact hprev
    exact (hpast.and (directed_advance_supported γ hA (n+1))).mono (fun _ he => he)

theorem directed_exiting_histories_supported {A : Set (Z × Z)} [StandardBorelSpace Z] [Nonempty Z]
    (γ : Measure (Z × Z)) [IsFiniteMeasure γ] (hA : ∀ᵐ w ∂γ, w ∈ A) (n : ℕ) :
    let a := γ.fst - directedCommon γ
    let h := directedAcceptance γ
    ∀ᵐ w ∂traceExit γ.condKernel h a n, traceSupported A (n+1) w := by
  exact ((directed_histories_supported γ hA n).2).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

end PhysicalSupport

#print axioms directed_exiting_histories_supported

#print axioms directed_bipartite_calibrated_histories
#print axioms directed_cut_history_calibration

#print axioms directed_cut_gain

#print axioms directed_history_edge_at_position
#print axioms traceExit_prefix_complete

#print axioms directed_physical_ending
#print axioms traceEndpoint_fst
end InvariantsUniversality.Transport.SharpRepair


open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace InvariantsUniversality.Transport.SharpRepair

variable {Z : Type*} [MeasurableSpace Z]

/-- Physical vertex at a chosen finite address in the stored history. -/
@[expose] def traceVertex : (n : ℕ) → Fin (n+1) → TraceHistory Z n → Z
  | 0, _ => id
  | n+1, i => Fin.lastCases Prod.snd (fun j => traceVertex n j ∘ Prod.fst) i

omit [MeasurableSpace Z] in
private theorem traceVertex_succLast (n : ℕ) :
    traceVertex (Z:=Z) (n+1) (Fin.last (n+1)) = (Prod.snd : TraceHistory Z (n+1) → Z) := by
  exact Fin.lastCases_last (motive := fun _ : Fin (n+2) => TraceHistory Z (n+1) → Z)
    (last := Prod.snd) (cast := fun j => traceVertex n j ∘ Prod.fst)

omit [MeasurableSpace Z] in
private theorem traceVertex_succCast (n : ℕ) (i : Fin (n+1)) :
    traceVertex (Z:=Z) (n+1) i.castSucc = traceVertex n i ∘ Prod.fst := by
  exact Fin.lastCases_castSucc (motive := fun _ : Fin (n+2) => TraceHistory Z (n+1) → Z)
    (last := Prod.snd) (cast := fun j => traceVertex n j ∘ Prod.fst) i

theorem measurable_traceVertex (n : ℕ) (i : Fin (n+1)) :
    Measurable (traceVertex (Z:=Z) n i) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => rw [traceVertex_succLast]; exact measurable_snd
    | cast j => rw [traceVertex_succCast]; exact (ih j).comp measurable_fst

omit [MeasurableSpace Z] in
theorem traceVertex_zero (n : ℕ) (w : TraceHistory Z n) :
    traceVertex n 0 w = traceFirst n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc := rfl
    rw [he,traceVertex_succCast]
    exact ih w.1

omit [MeasurableSpace Z] in
theorem traceVertex_last (n : ℕ) (w : TraceHistory Z n) :
    traceVertex n (Fin.last n) w = traceLast n w := by
  cases n
  · rfl
  · rw [traceVertex_succLast]
    rfl

omit [MeasurableSpace Z] in
private theorem vertexCast (n : ℕ) (i : Fin (n+1)) (w : TraceHistory Z (n+1)) :
    traceVertex (n+1) i.castSucc w = traceVertex n i w.1 := congrFun (traceVertex_succCast n i) w

omit [MeasurableSpace Z] in
theorem traceSupported_adjacency {A : Set (Z × Z)} (n : ℕ) (w : TraceHistory Z n)
    (h : traceSupported A n w) (i : Fin n) :
    (traceVertex n i.castSucc w,traceVertex n i.succ w) ∈ A := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last,traceVertex_last,vertexCast,traceVertex_last]
      exact h.2
    | cast j =>
      rw [Fin.succ_castSucc,vertexCast,vertexCast]
      exact ih w.1 h.1 j

section Tagged

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def taggedEdge (R : X → Y → Prop) (z : TaggedNode X Y × TaggedNode X Y) : Prop :=
  (z.1.1 = false ∧ z.2.1 = true ∧ R z.1.2.1 z.2.2.2) ∨
  (z.1.1 = true ∧ z.2.1 = false ∧ R z.2.2.1 z.1.2.2)

omit [MeasurableSpace X] [MeasurableSpace Y] in
private theorem taggedEdge_flip {R : X → Y → Prop} {u v : TaggedNode X Y}
    (h : taggedEdge R (u,v)) : v.1 = !u.1 := by
  rcases h with ⟨hu,hv,_⟩|⟨hu,hv,_⟩
  · change u.1 = false at hu
    change v.1 = true at hv
    rw [hu,hv]
    exact Bool.not_false.symm
  · change u.1 = true at hu
    change v.1 = false at hv
    rw [hu,hv]
    exact Bool.not_true.symm

theorem measurable_taggedEdge (R : X → Y → Prop) (hR : MeasurableSet {p : X × Y | R p.1 p.2}) :
    MeasurableSet {z : TaggedNode X Y × TaggedNode X Y | taggedEdge R z} := by
  let left (z : TaggedNode X Y × TaggedNode X Y) := z.1.1
  let right (z : TaggedNode X Y × TaggedNode X Y) := z.2.1
  let forward (z : TaggedNode X Y × TaggedNode X Y) := (z.1.2.1,z.2.2.2)
  let backward (z : TaggedNode X Y × TaggedNode X Y) := (z.2.2.1,z.1.2.2)
  have hL : Measurable left := measurable_fst.comp measurable_fst
  have hQ : Measurable right := measurable_fst.comp measurable_snd
  have hF : Measurable forward :=
    ((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_snd).comp measurable_snd)
  have hB : Measurable backward :=
    ((measurable_fst.comp measurable_snd).comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).comp measurable_fst)
  exact ((hL (measurableSet_singleton false)).inter
      ((hQ (measurableSet_singleton true)).inter (hF hR))).union
    ((hL (measurableSet_singleton true)).inter
      ((hQ (measurableSet_singleton false)).inter (hB hR)))

theorem bipartite_flow_supported (R : X → Y → Prop) (hR : MeasurableSet {z : X × Y | R z.1 z.2})
    (x₀ : X) (y₀ : Y) (σ π : Measure (X × Y))
    (hs : ∀ᵐ z ∂σ, R z.1 z.2) (hp : ∀ᵐ z ∂π, R z.1 z.2) :
    ∀ᵐ z ∂directedBipartiteFlow x₀ y₀ σ π, taggedEdge R z := by
  rw [directedBipartiteFlow,ae_add_measure_iff]
  constructor
  · rw [ae_map_iff (measurable_forwardTag x₀ y₀).aemeasurable (measurable_taggedEdge R hR)]
    exact hs.mono (fun z hz => Or.inl ⟨rfl,rfl,hz⟩)
  · rw [ae_map_iff (measurable_reverseTag x₀ y₀).aemeasurable (measurable_taggedEdge R hR)]
    exact hp.mono (fun z hz => Or.inr ⟨rfl,rfl,hz⟩)

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- Starting on the left forces the literal alternating tag at every
finite address of the actual stored vertex path. -/
theorem traceTagged_parity (R : X → Y → Prop) (n : ℕ) (w : TraceHistory (TaggedNode X Y) n)
    (h : traceSupported {z | taggedEdge R z} n w) (hStart : (traceFirst n w).1 = false) :
    ∀ i : Fin (n+1), (traceVertex n i w).1 = decide (i.val % 2 = 1) := by
  have base : ∀ k : ℕ, ∀ hk : k ≤ n,
      (traceVertex n ⟨k,Nat.lt_succ_of_le hk⟩ w).1 = decide (k % 2 = 1) := by
    intro k
    induction k with
    | zero =>
      intro hk
      change (traceVertex n 0 w).1 = false
      rw [traceVertex_zero,hStart]
    | succ k ih =>
      intro hk
      have hkn : k < n := by omega
      have he := traceSupported_adjacency n w h (⟨k,hkn⟩ : Fin n)
      have hf := taggedEdge_flip he
      have hi := ih (Nat.le_of_lt hkn)
      change (traceVertex n ⟨k+1,_⟩ w).1 = !(traceVertex n ⟨k,_⟩ w).1 at hf
      rw [hf,hi]
      by_cases hp : k % 2 = 1
      · have hh : (k+1) % 2 ≠ 1 := by omega
        simp [hp,hh]
      · have hh : (k+1) % 2 = 1 := by omega
        simp [hp,hh]
  exact fun i => base i.val (Nat.le_of_lt_succ i.isLt)

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem traceTagged_oddLength (R : X → Y → Prop) (n : ℕ) (w : TraceHistory (TaggedNode X Y) n)
    (h : traceSupported {z | taggedEdge R z} n w)
    (hStart : (traceFirst n w).1 = false) (hEnd : (traceLast n w).1 = true) :
    n % 2 = 1 := by
  have he := traceTagged_parity R n w h hStart (Fin.last n)
  rwa [traceVertex_last,hEnd,Fin.val_last,eq_comm,decide_eq_true_eq] at he

private def xAddress (k : ℕ) (i : Fin (k+1)) : Fin (2*k+2) := ⟨2*i.val,by omega⟩
private def yAddress (k : ℕ) (i : Fin (k+1)) : Fin (2*k+2) := ⟨2*i.val+1,by omega⟩

/-- Read the actual original-space alternating word at the physical
left and right vertices, without the unused tag-product coordinates. -/
def readTaggedWord (k : ℕ) (w : TraceHistory (TaggedNode X Y) (2*k+1)) :
    (Fin (k+1) → X) × (Fin (k+1) → Y) :=
  (fun i => (traceVertex (2*k+1) (xAddress k i) w).2.1,
    fun i => (traceVertex (2*k+1) (yAddress k i) w).2.2)

theorem measurable_readTaggedWord (k : ℕ) : Measurable (readTaggedWord (X:=X) (Y:=Y) k) := by
  exact (Measurable.of_eval fun i =>
    (measurable_fst.comp measurable_snd).comp (measurable_traceVertex _ _)).prodMk
    (Measurable.of_eval fun i =>
      (measurable_snd.comp measurable_snd).comp (measurable_traceVertex _ _))

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem readTaggedWord_edges (R : X → Y → Prop) (k : ℕ) (w : TraceHistory (TaggedNode X Y) (2*k+1))
    (h : traceSupported {z | taggedEdge R z} (2*k+1) w)
    (hStart : (traceFirst (2*k+1) w).1 = false) :
    (∀ i : Fin (k+1), R ((readTaggedWord k w).1 i) ((readTaggedWord k w).2 i)) ∧
    (∀ i : Fin k, R ((readTaggedWord k w).1 i.succ) ((readTaggedWord k w).2 i.castSucc)) := by
  have hParity := traceTagged_parity R _ w h hStart
  constructor
  · intro i
    let j : Fin (2*k+1) := ⟨2*i.val,by omega⟩
    have hEdge := traceSupported_adjacency _ w h j
    have hEven : (traceVertex (2*k+1) j.castSucc w).1 = false := by
      simpa [j,Fin.val_castSucc] using hParity j.castSucc
    rcases hEdge with he|he
    · exact he.2.2
    · simp [hEven] at he
  · intro i
    let j : Fin (2*k+1) := ⟨2*i.val+1,by omega⟩
    have hEdge := traceSupported_adjacency _ w h j
    have hOdd : (traceVertex (2*k+1) j.castSucc w).1 = true := by
      simpa [j,Fin.val_castSucc] using hParity j.castSucc
    rcases hEdge with he|he
    · simp [hOdd] at he
    · have hj : j.succ = xAddress k i.succ := Fin.ext (by simp [j,xAddress]; omega)
      have hi : j.castSucc = yAddress k i.castSucc := Fin.ext rfl
      simpa only [hj,hi,readTaggedWord] using he.2.2

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem readTaggedWord_endpoints (k : ℕ) (w : TraceHistory (TaggedNode X Y) (2*k+1)) :
    (readTaggedWord k w).1 0 = (traceFirst (2*k+1) w).2.1 ∧
    (readTaggedWord k w).2 (Fin.last k) = (traceLast (2*k+1) w).2.2 := by
  have hx : xAddress k 0 = 0 := Fin.ext rfl
  have hy : yAddress k (Fin.last k) = Fin.last (2*k+1) := Fin.ext rfl
  constructor
  · change (traceVertex _ (xAddress k 0) w).2.1 = _
    rw [hx]
    exact congrArg (fun z : TaggedNode X Y => z.2.1) (traceVertex_zero _ w)
  · change (traceVertex _ (yAddress k (Fin.last k)) w).2.2 = _
    rw [hy]
    exact congrArg (fun z : TaggedNode X Y => z.2.2) (traceVertex_last _ w)

variable [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]

set_option maxHeartbeats 1000000 in
/-- Exact mass of genuinely alternating original-space words extracted
from the calibrated directed histories. The measure family records the
whole word; success is not checked just at its two endpoints. -/
theorem directed_physical_word_bank_realized (R : X → Y → Prop) (hR : MeasurableSet {z : X × Y | R z.1 z.2})
    (x₀ : X) (y₀ : Y) (σ π : Measure (X × Y)) [IsFiniteMeasure σ] [IsFiniteMeasure π]
    (hs : ∀ᵐ z ∂σ, R z.1 z.2) (hp : ∀ᵐ z ∂π, R z.1 z.2) :
    let γ := directedBipartiteFlow x₀ y₀ σ π
    ∃ η : (n : ℕ) → Measure (TraceHistory (TaggedNode X Y) (n+1)),
      (∀ n, η n ≤ traceExit γ.condKernel (directedAcceptance γ) (γ.fst - directedCommon γ) n) ∧
      (∀ n, ∀ᵐ w ∂η n, (traceFirst (n+1) w).1 = false ∧ (traceLast (n+1) w).1 = true) ∧
      (∀ k, η (2*k+1) = 0) ∧
      let B (k : ℕ) := (η (2*k)).map (readTaggedWord k)
      (∑' k, B k Set.univ) = σ Set.univ - π Set.univ ∧
      ∀ k, ∀ᵐ w ∂B k, (∀ i : Fin (k+1), R (w.1 i) (w.2 i)) ∧
        (∀ i : Fin k, R (w.1 i.succ) (w.2 i.castSucc)) := by
  let γ := directedBipartiteFlow x₀ y₀ σ π
  let L := leftTag X Y
  let cut (n : ℕ) := (fun z : TraceHistory (TaggedNode X Y) (n+1) =>
    (traceFirst (n+1) z,traceLast (n+1) z)) ⁻¹' (L ×ˢ Lᶜ)
  obtain ⟨η,hMass,hEta⟩ := directed_bipartite_calibrated_histories x₀ y₀ σ π
  have hFlow : ∀ᵐ z ∂γ, taggedEdge R z := bipartite_flow_supported R hR x₀ y₀ σ π hs hp
  have hSupport (n : ℕ) :
      ∀ᵐ w ∂η n, traceSupported {z | taggedEdge R z} (n+1) w :=
    (directed_exiting_histories_supported γ hFlow n).filter_mono
      (Measure.absolutelyContinuous_of_le (hEta n).1).ae_le
  have hCross (n : ℕ) : ∀ᵐ w ∂η n, (traceFirst (n+1) w).1 = false ∧
      (traceLast (n+1) w).1 = true := by
    have hh : ∀ᵐ w ∂η n, w ∈ cut n := ae_iff.mpr (hEta n).2
    refine hh.mono fun w hw => ⟨hw.1,?_⟩
    have hv : (traceLast (n+1) w).1 ≠ false := hw.2
    exact Bool.eq_true_of_ne_false hv
  have hZero (k : ℕ) : η (2*k+1) Set.univ = 0 := by
    have hfalse : ∀ᵐ w ∂η (2*k+1), False := by
      filter_upwards [hCross (2*k+1),hSupport (2*k+1)] with w hLR hP
      have hOdd := traceTagged_oddLength R (2*k+1+1) w hP hLR.1 hLR.2
      omega
    simpa using (ae_iff.mp hfalse)
  have hOddZero (k : ℕ) : η (2*k+1) = 0 := by
    ext s hs
    calc
      _ = 0 := measure_mono_null (Set.subset_univ s) (hZero k)
      _ = _ := by simp
  let B (k : ℕ) := (η (2*k)).map (readTaggedWord k)
  refine ⟨η,fun n => (hEta n).1,hCross,hOddZero,?_,?_⟩
  · change (∑' k, B k Set.univ) = _
    have he (k : ℕ) : B k Set.univ = η (2*k) Set.univ := by
      rw [show B k = (η (2*k)).map (readTaggedWord k) from rfl,
        Measure.map_apply (measurable_readTaggedWord k) MeasurableSet.univ,Set.preimage_univ]
    simp_rw [he]
    have hAll := tsum_even_add_odd (f := fun n => η n Set.univ) ENNReal.summable ENNReal.summable
    simpa [hZero] using hAll.trans hMass
  · intro k
    have hMe1 : MeasurableSet {w : (Fin (k+1) → X) × (Fin (k+1) → Y) |
        ∀ i : Fin (k+1), R (w.1 i) (w.2 i)} := by
      rw [show {w : (Fin (k+1) → X) × (Fin (k+1) → Y) | ∀ i : Fin (k+1), R (w.1 i) (w.2 i)} =
          ⋂ i, (fun w => (w.1 i,w.2 i)) ⁻¹' {z : X × Y | R z.1 z.2} by ext; simp]
      exact MeasurableSet.iInter (fun i =>
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)) hR)
    have hMe2 : MeasurableSet {w : (Fin (k+1) → X) × (Fin (k+1) → Y) |
        ∀ i : Fin k, R (w.1 i.succ) (w.2 i.castSucc)} := by
      rw [show {w : (Fin (k+1) → X) × (Fin (k+1) → Y) |
          ∀ i : Fin k, R (w.1 i.succ) (w.2 i.castSucc)} =
          ⋂ i : Fin k, (fun w => (w.1 i.succ,w.2 i.castSucc)) ⁻¹' {z : X × Y | R z.1 z.2} by ext; simp]
      exact MeasurableSet.iInter (fun i =>
        (((measurable_pi_apply i.succ).comp measurable_fst).prodMk
          ((measurable_pi_apply i.castSucc).comp measurable_snd)) hR)
    change ∀ᵐ w ∂(η (2*k)).map (readTaggedWord k), _
    apply (ae_map_iff (measurable_readTaggedWord k).aemeasurable (hMe1.inter hMe2)).mpr
    exact ((hCross (2*k)).and (hSupport (2*k))).mono
      (fun w hw => readTaggedWord_edges R k w hw.2 hw.1.1)

#print axioms directed_physical_word_bank_realized

end Tagged

section EndpointBudgets

variable [StandardBorelSpace Z] [Nonempty Z]

omit [StandardBorelSpace Z] [Nonempty Z] in
private theorem measure_le_restrict_of_ae_mem {μ ν : Measure Z} {s : Set Z}
    (h : μ ≤ ν) (hs : ∀ᵐ x ∂μ, x ∈ s) : μ ≤ ν.restrict s := by
  calc
    μ = μ.restrict s := (Measure.restrict_eq_self_of_ae_mem hs).symm
    _ ≤ ν.restrict s := Measure.restrict_mono (fun _ ha => ha) h

/-- Selecting crossing histories preserves the original start and exit
budgets within the two opposing sides, as physical measures. -/
theorem directed_cut_selected_endpoint_budgets (γ : Measure (Z × Z)) [IsFiniteMeasure γ]
    (L : Set Z) (hL : MeasurableSet L)
    (η : (n : ℕ) → Measure (TraceHistory Z (n+1)))
    (hη : ∀ n, η n ≤ traceExit γ.condKernel (directedAcceptance γ) (γ.fst - directedCommon γ) n)
    (hCross : ∀ n, ∀ᵐ w ∂η n, traceFirst (n+1) w ∈ L ∧ traceLast (n+1) w ∉ L) :
    Measure.sum (fun n => (η n).map (traceFirst (n+1))) ≤ (γ.fst - directedCommon γ).restrict L ∧
    Measure.sum (fun n => (η n).map (traceLast (n+1))) ≤ (γ.snd - directedCommon γ).restrict Lᶜ := by
  let h := directedAcceptance γ
  let a := γ.fst - directedCommon γ
  let ηF := Measure.sum (fun n => (η n).map (traceFirst (n+1)))
  let ηL := Measure.sum (fun n => (η n).map (traceLast (n+1)))
  have h₁ : ηF ≤ (traceEndpointLaw γ.condKernel h a).fst := by
    rw [(traceEndpoint_marginals γ.condKernel h a).1]
    apply Measure.le_iff.mpr
    intro s hs
    change (Measure.sum (fun n => (η n).map (traceFirst (n+1)))) s ≤ _
    rw [Measure.sum_apply _ hs,Measure.sum_apply _ hs]
    exact ENNReal.tsum_le_tsum (fun n => Measure.map_mono (hη n) (measurable_traceFirst _) s)
  have h₂ : ηL ≤ (traceEndpointLaw γ.condKernel h a).snd := by
    rw [(traceEndpoint_marginals γ.condKernel h a).2]
    apply Measure.le_iff.mpr
    intro s hs
    change (Measure.sum (fun n => (η n).map (traceLast (n+1)))) s ≤ _
    rw [Measure.sum_apply _ hs,Measure.sum_apply _ hs]
    exact ENNReal.tsum_le_tsum (fun n => Measure.map_mono (hη n) (measurable_traceLast _) s)
  obtain ⟨hF,hS⟩ := directed_physical_ending γ
  change (traceEndpointLaw γ.condKernel h a).fst = _ at hF
  change (traceEndpointLaw γ.condKernel h a).snd ≤ _ at hS
  refine ⟨measure_le_restrict_of_ae_mem (h₁.trans_eq hF) ?_,
    measure_le_restrict_of_ae_mem (h₂.trans hS) ?_⟩
  · rw [ae_iff]
    change (Measure.sum (fun n => (η n).map (traceFirst (n+1)))) Lᶜ = 0
    rw [Measure.sum_apply _ hL.compl]
    have hEach (n : ℕ) : ((η n).map (traceFirst (n+1))) Lᶜ = 0 := by
      rw [Measure.map_apply (measurable_traceFirst _) hL.compl]
      exact ae_iff.mp ((hCross n).mono (fun _ hw => hw.1))
    simp [hEach]
  · rw [ae_iff]
    change (Measure.sum (fun n => (η n).map (traceLast (n+1)))) (Lᶜ)ᶜ = 0
    rw [compl_compl,Measure.sum_apply _ hL]
    have hEach (n : ℕ) : ((η n).map (traceLast (n+1))) L = 0 := by
      rw [Measure.map_apply (measurable_traceLast _) hL]
      have he := ae_iff.mp ((hCross n).mono (fun _ hw => hw.2))
      change (η n) {w | traceLast (n+1) w ∈ L} = 0
      simpa only [not_not] using he
    simp [hEach]

end EndpointBudgets

#print axioms directed_cut_selected_endpoint_budgets

#print axioms readTaggedWord_edges
#print axioms bipartite_flow_supported
#print axioms traceTagged_oddLength
end InvariantsUniversality.Transport.SharpRepair


open MeasureTheory
open scoped ENNReal BigOperators ProbabilityTheory

namespace InvariantsUniversality.Transport.SharpRepair

@[expose] def exitIndex (m : ℕ) : ℕ → ℕ
  | 0 => m
  | k+1 => (m+1)+k

private theorem exitIndex_eq (m k : ℕ) : exitIndex m k = m+k := by
  cases k
  · rfl
  · simp only [exitIndex]
    omega

@[expose] def positionAt (m k : ℕ) : Fin (exitIndex m k+1) :=
  ⟨m,by rw [exitIndex_eq]; omega⟩

private def exitTriangle : (ℕ × ℕ) ≃ (Σ n, Fin (n+1)) where
  toFun p := ⟨exitIndex p.1 p.2,positionAt p.1 p.2⟩
  invFun p := (p.2.val,p.1-p.2.val)
  left_inv p := by
    rcases p with ⟨m,k⟩
    change (m,exitIndex m k - m) = (m,k)
    apply Prod.ext
    · rfl
    · change exitIndex m k - m = k
      rw [exitIndex_eq]
      omega
  right_inv p := by
    rcases p with ⟨n,i⟩
    have he : exitIndex i.val (n-i.val) = n := by rw [exitIndex_eq]; have h := i.isLt; omega
    exact Sigma.ext he ((Fin.heq_ext_iff (congrArg (fun k : ℕ => k+1) he)).2 rfl)

theorem ennreal_tsum_exit_triangle (F : (n : ℕ) → Fin (n+1) → ℝ≥0∞) :
    (∑' n, ∑ i, F n i) =
      ∑' m, (F m (Fin.last m) + ∑' k, F ((m+1)+k) (positionAt m (k+1))) := by
  calc
    _ = ∑' p : (Σ n, Fin (n+1)), F p.1 p.2 := by
      rw [ENNReal.tsum_sigma]
      simp_rw [tsum_fintype]
    _ = ∑' p : ℕ × ℕ, F (exitIndex p.1 p.2) (positionAt p.1 p.2) :=
      (exitTriangle.tsum_eq (fun p => F p.1 p.2)).symm
    _ = ∑' m, (F m (Fin.last m) + ∑' k, F ((m+1)+k) (positionAt m (k+1))) := by
      rw [ENNReal.tsum_prod (f := fun m k => F (exitIndex m k) (positionAt m k))]
      apply tsum_congr
      intro m
      rw [tsum_eq_zero_add' ENNReal.summable]
      rfl

variable {Z : Type*} [MeasurableSpace Z]

/-- Edge at the specified physical slot in a stored record with n edges. -/
def traceAdjacent (n : ℕ) (i : Fin n) (w : TraceHistory Z n) : Z × Z :=
  (traceVertex n i.castSucc w,traceVertex n i.succ w)

theorem measurable_traceAdjacent (n : ℕ) (i : Fin n) : Measurable (traceAdjacent (Z:=Z) n i) :=
  (measurable_traceVertex n i.castSucc).prodMk (measurable_traceVertex n i.succ)

omit [MeasurableSpace Z] in
private theorem traceAdjacent_end (n : ℕ) (w : TraceHistory Z (n+1)) :
    traceAdjacent (n+1) (Fin.last n) w = traceEdgeRead n w := by
  unfold traceAdjacent traceEdgeRead
  rw [Fin.succ_last,traceVertex_last]
  exact Prod.ext ((congrFun (traceVertex_succCast n (Fin.last n)) w).trans
    (traceVertex_last n w.1)) rfl

omit [MeasurableSpace Z] in
private theorem traceAdjacent_cast (n : ℕ) (i : Fin n) (w : TraceHistory Z (n+1)) :
    traceAdjacent (n+1) i.castSucc w = traceAdjacent n i w.1 := by
  unfold traceAdjacent
  rw [Fin.succ_castSucc,traceVertex_succCast,traceVertex_succCast]
  rfl

omit [MeasurableSpace Z] in
/-- Reading an early edge through a retained prefix is the identical
edge in the actual full history; indices are absolute. -/
theorem traceAdjacent_in_prefix (m k : ℕ) (w : TraceHistory Z ((m+1)+k)) :
    traceAdjacent ((m+1)+k) ⟨m,by omega⟩ w =
      traceEdgeRead m (tracePrefix (m+1) k w) := by
  induction k with
  | zero => exact traceAdjacent_end m w
  | succ k ih =>
    let i : Fin ((m+1)+k) := ⟨m,by omega⟩
    have he : (⟨m,by omega⟩ : Fin ((m+1)+(k+1))) = i.castSucc := Fin.ext rfl
    rw [he]
    exact (traceAdjacent_cast (m+1+k) i w).trans (ih w.1)

section Occupation
variable [StandardBorelSpace Z] [Nonempty Z]

noncomputable def departingEdgeOccupation
    (η : (n : ℕ) → Measure (TraceHistory Z (n+1))) : Measure (Z × Z) :=
  Measure.sum (fun n => ∑ i : Fin (n+1), (η n).map (traceAdjacent (n+1) i))

/-- The sum over all retained exits and all individual edge occurrences
fits the original directed edge flow. Each occurrence is counted, even
if the same edge occurs repeatedly in one or many histories. -/
theorem directed_selected_exit_edges_le (γ : Measure (Z × Z)) [IsFiniteMeasure γ]
    (η : (n : ℕ) → Measure (TraceHistory Z (n+1)))
    (hη : ∀ n, η n ≤ traceExit γ.condKernel (directedAcceptance γ) (γ.fst - directedCommon γ) n) :
    departingEdgeOccupation η ≤ γ := by
  let h := directedAcceptance γ
  let a := γ.fst - directedCommon γ
  let v := arrivalsIter γ.condKernel h a
  let ξ (n : ℕ) := traceExit γ.condKernel h a n
  have hmono : departingEdgeOccupation η ≤ departingEdgeOccupation ξ := by
    apply Measure.le_iff.mpr
    intro s hs
    rw [departingEdgeOccupation,departingEdgeOccupation,Measure.sum_apply _ hs,Measure.sum_apply _ hs]
    apply ENNReal.tsum_le_tsum
    intro n
    rw [Measure.finsetSum_apply,Measure.finsetSum_apply]
    exact Finset.sum_le_sum (fun i _ => Measure.map_mono (hη n) (measurable_traceAdjacent _ _) s)
  refine hmono.trans ?_
  apply Measure.le_iff.mpr
  intro s hs
  let F (n : ℕ) (i : Fin (n+1)) := ((ξ n).map (traceAdjacent (n+1) i)) s
  have he : departingEdgeOccupation ξ s = ∑' n, ∑ i, F n i := by
    rw [departingEdgeOccupation,Measure.sum_apply _ hs]
    exact tsum_congr (fun n => Measure.finsetSum_apply _ _ _)
  rw [he,ennreal_tsum_exit_triangle F]
  have hW (m : ℕ) : F m (Fin.last m) + (∑' k, F ((m+1)+k) (positionAt m (k+1))) =
      (v m ⊗ₘ γ.condKernel) s := by
    have hOcc := congrArg (fun μ : Measure (Z × Z) => μ s) (directed_history_edge_at_position γ m)
    change ((ξ m).map (traceEdgeRead m) +
      Measure.sum (fun k => ((ξ ((m+1)+k)).map (tracePrefix (m+1) (k+1))).map (traceEdgeRead m))) s
      = (v m ⊗ₘ γ.condKernel) s at hOcc
    rw [Measure.add_apply,Measure.sum_apply _ hs] at hOcc
    have h₁ : F m (Fin.last m) = ((ξ m).map (traceEdgeRead m)) s := by
      change ((ξ m).map (traceAdjacent (m+1) (Fin.last m))) s = _
      have E : traceAdjacent (Z:=Z) (m+1) (Fin.last m) = traceEdgeRead m :=
        funext (traceAdjacent_end m)
      rw [E]
    have h₂ (k : ℕ) : F ((m+1)+k) (positionAt m (k+1)) =
        (((ξ ((m+1)+k)).map (tracePrefix (m+1) (k+1))).map (traceEdgeRead m)) s := by
      rw [Measure.map_map (measurable_traceEdgeRead _) (measurable_tracePrefix _ _)]
      change ((ξ ((m+1)+k)).map (traceAdjacent (((m+1)+k)+1) (positionAt m (k+1)))) s = _
      congr 2
      funext w
      exact traceAdjacent_in_prefix m (k+1) w
    rw [h₁]
    simp_rw [h₂]
    exact hOcc
  simp_rw [hW]
  have hb := directed_edges_occupation γ s
  change Measure.sum (fun n => v n ⊗ₘ γ.condKernel) s ≤ γ s at hb
  rwa [Measure.sum_apply _ hs] at hb

end Occupation

#print axioms directed_selected_exit_edges_le
#print axioms ennreal_tsum_exit_triangle
end InvariantsUniversality.Transport.SharpRepair


open MeasureTheory
open scoped ENNReal BigOperators MeasureTheory

namespace InvariantsUniversality.Transport.SharpRepair

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

abbrev PhysicalPathBank (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] :=
  (n : ℕ) → Measure ((Fin (n+1) → X) × (Fin (n+1) → Y))

private def pathFwd (n : ℕ) (i : Fin (n+1))
    (w : (Fin (n+1) → X) × (Fin (n+1) → Y)) : X × Y := (w.1 i,w.2 i)

private def pathBwd (n : ℕ) (i : Fin n)
    (w : (Fin (n+1) → X) × (Fin (n+1) → Y)) : X × Y := (w.1 i.succ,w.2 i.castSucc)

private theorem measurable_pathFwd (n : ℕ) (i : Fin (n+1)) :
    Measurable (pathFwd (X:=X) (Y:=Y) n i) :=
  ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)

private theorem measurable_pathBwd (n : ℕ) (i : Fin n) :
    Measurable (pathBwd (X:=X) (Y:=Y) n i) :=
  ((measurable_pi_apply i.succ).comp measurable_fst).prodMk
    ((measurable_pi_apply i.castSucc).comp measurable_snd)

noncomputable def pathForwardLaw (B : PhysicalPathBank X Y) : Measure (X × Y) :=
  Measure.sum (fun n => ∑ i, (B n).map (pathFwd n i))

noncomputable def pathBackwardLaw (B : PhysicalPathBank X Y) : Measure (X × Y) :=
  Measure.sum (fun n => ∑ i, (B n).map (pathBwd n i))

noncomputable def pathStartLaw (B : PhysicalPathBank X Y) : Measure X :=
  Measure.sum (fun n => (B n).map (fun w => w.1 0))

noncomputable def pathEndLaw (B : PhysicalPathBank X Y) : Measure Y :=
  Measure.sum (fun n => (B n).map (fun w => w.2 (Fin.last n)))

private theorem transport_map_finset {A C I : Type*} [MeasurableSpace A] [MeasurableSpace C]
    (s : Finset I) (m : I → Measure A) (f : A → C) (hf : Measurable f) :
    (∑ i ∈ s, m i).map f = ∑ i ∈ s, (m i).map f := by
  ext u hu
  simp only [Measure.map_apply hf hu,Measure.finsetSum_apply]

/-- The exact affine boundary identities. All atoms here are measures
of the actual paired physical locations, never merely counts. -/
theorem pathBank_boundary (B : PhysicalPathBank X Y) :
    (pathForwardLaw B).fst = pathStartLaw B + (pathBackwardLaw B).fst ∧
    (pathForwardLaw B).snd = pathEndLaw B + (pathBackwardLaw B).snd := by
  constructor
  · change (pathForwardLaw B).map Prod.fst = pathStartLaw B + (pathBackwardLaw B).map Prod.fst
    rw [pathForwardLaw,pathStartLaw,pathBackwardLaw,Measure.map_sum measurable_fst.aemeasurable,
      Measure.map_sum measurable_fst.aemeasurable,Measure.sum_add_sum]
    congr 1
    funext n
    rw [transport_map_finset _ _ _ measurable_fst,transport_map_finset _ _ _ measurable_fst,
      Fin.sum_univ_succ]
    congr 1
    · rw [Measure.map_map measurable_fst (measurable_pathFwd n 0)]
      rfl
    · apply Finset.sum_congr rfl
      intro i _
      rw [Measure.map_map measurable_fst (measurable_pathFwd n i.succ),
        Measure.map_map measurable_fst (measurable_pathBwd n i)]
      rfl
  · change (pathForwardLaw B).map Prod.snd = pathEndLaw B + (pathBackwardLaw B).map Prod.snd
    rw [pathForwardLaw,pathEndLaw,pathBackwardLaw,Measure.map_sum measurable_snd.aemeasurable,
      Measure.map_sum measurable_snd.aemeasurable,Measure.sum_add_sum]
    congr 1
    funext n
    rw [transport_map_finset _ _ _ measurable_snd,transport_map_finset _ _ _ measurable_snd,
      Fin.sum_univ_castSucc,add_comm]
    congr 1
    · rw [Measure.map_map measurable_snd (measurable_pathFwd n (Fin.last n))]
      rfl
    · apply Finset.sum_congr rfl
      intro i _
      rw [Measure.map_map measurable_snd (measurable_pathFwd n i.castSucc),
        Measure.map_map measurable_snd (measurable_pathBwd n i)]
      rfl

theorem pathBank_start_mass (B : PhysicalPathBank X Y) :
    (pathStartLaw B) Set.univ = ∑' n, B n Set.univ := by
  rw [pathStartLaw,Measure.sum_apply _ MeasurableSet.univ]
  apply tsum_congr
  intro n
  rw [Measure.map_apply (f := fun w : (Fin (n+1) → X) × (Fin (n+1) → Y) => w.1 0)
    ((measurable_pi_apply 0).comp measurable_fst) MeasurableSet.univ,Set.preimage_univ]

theorem pathBank_backward_mass (B : PhysicalPathBank X Y) :
    (pathBackwardLaw B) Set.univ = ∑' n : ℕ, (n : ℝ≥0∞) * B n Set.univ := by
  rw [pathBackwardLaw,Measure.sum_apply _ MeasurableSet.univ]
  apply tsum_congr
  intro n
  simp only [Measure.finsetSum_apply,Measure.map_apply (measurable_pathBwd _ _) MeasurableSet.univ,
    Set.preimage_univ,Finset.sum_const,Finset.card_fin,nsmul_eq_mul]

theorem pathBank_backward_cap (B : PhysicalPathBank X Y) (d : ℝ≥0∞)
    (h : ∀ n : ℕ, d < (n : ℝ≥0∞) → B n = 0) :
    pathBackwardLaw B Set.univ ≤ d * pathStartLaw B Set.univ := by
  rw [pathBank_backward_mass,pathBank_start_mass,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  by_cases hn : d < (n : ℝ≥0∞)
  · simp [h n hn]
  · have he : (n : ℝ≥0∞) ≤ d := le_of_not_gt hn
    gcongr

private theorem signed_sub_variation_le {C : Type*} [MeasurableSpace C]
    (F G : Measure C) [IsFiniteMeasure F] [IsFiniteMeasure G] :
    (F.toSignedMeasure - G.toSignedMeasure).totalVariation ≤ F + G := by
  rw [SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  exact add_le_add Measure.sub_le Measure.sub_le

noncomputable def flipPhysicalPaths (π : Measure (X × Y)) (B : PhysicalPathBank X Y) :
    Measure (X × Y) := π - pathBackwardLaw B + pathForwardLaw B

/-- After flipping the paths, both marginals receive exactly their
respective outgoing boundary masses. -/
theorem flipPhysicalPaths_marginals (π : Measure (X × Y)) [IsFiniteMeasure π]
    (B : PhysicalPathBank X Y) (hB : pathBackwardLaw B ≤ π) :
    (flipPhysicalPaths π B).fst = π.fst + pathStartLaw B ∧
    (flipPhysicalPaths π B).snd = π.snd + pathEndLaw B := by
  have := isFiniteMeasure_of_le π hB
  have h := Measure.sub_add_cancel_of_le hB
  have hF : (π - pathBackwardLaw B).fst + (pathBackwardLaw B).fst = π.fst := by
    change (π - pathBackwardLaw B).map Prod.fst + (pathBackwardLaw B).map Prod.fst = π.map Prod.fst
    rw [← Measure.map_add _ _ measurable_fst,h]
  have hS : (π - pathBackwardLaw B).snd + (pathBackwardLaw B).snd = π.snd := by
    change (π - pathBackwardLaw B).map Prod.snd + (pathBackwardLaw B).map Prod.snd = π.map Prod.snd
    rw [← Measure.map_add _ _ measurable_snd,h]
  obtain ⟨h₁,h₂⟩ := pathBank_boundary B
  constructor
  · change (flipPhysicalPaths π B).map Prod.fst = _
    rw [flipPhysicalPaths,Measure.map_add _ _ measurable_fst]
    change (π - pathBackwardLaw B).fst + (pathForwardLaw B).fst = _
    rw [h₁]
    calc
      _ = ((π - pathBackwardLaw B).fst + (pathBackwardLaw B).fst) + pathStartLaw B := by ac_rfl
      _ = _ := by rw [hF]
  · change (flipPhysicalPaths π B).map Prod.snd = _
    rw [flipPhysicalPaths,Measure.map_add _ _ measurable_snd]
    change (π - pathBackwardLaw B).snd + (pathForwardLaw B).snd = _
    rw [h₂]
    calc
      _ = ((π - pathBackwardLaw B).snd + (pathBackwardLaw B).snd) + pathEndLaw B := by ac_rfl
      _ = _ := by rw [hS]

set_option maxHeartbeats 1000000 in
/-- The actual positive path flip preserves feasibility and has the
printed exact gain and full-variation upper bound. The path budget is
an input law, not an assumed optimizer or an existence premise. -/
theorem flipPhysicalPaths_certificate (π : Measure (X × Y)) [IsFiniteMeasure π]
    (B : PhysicalPathBank X Y) (a : Measure X) (b : Measure Y)
    [IsFiniteMeasure a] [IsFiniteMeasure b]
    (hB : pathBackwardLaw B ≤ π)
    (hA : pathStartLaw B ≤ a - π.fst) (hD : pathEndLaw B ≤ b - π.snd)
    (hπA : π.fst ≤ a) (hπD : π.snd ≤ b)
    (R : X → Y → Prop) (hRπ : ∀ᵐ p ∂π, R p.1 p.2)
    (hRF : ∀ᵐ p ∂pathForwardLaw B, R p.1 p.2)
    (d : ℝ≥0∞) (hCap : ∀ n : ℕ, d < (n : ℝ≥0∞) → B n = 0) :
    let ρ := flipPhysicalPaths π B
    let δ := pathStartLaw B Set.univ
    ∃ fin : IsFiniteMeasure ρ, letI := fin
      ρ.fst ≤ a ∧ ρ.snd ≤ b ∧ (∀ᵐ p ∂ρ, R p.1 p.2) ∧
      ρ Set.univ = π Set.univ + δ ∧
      (ρ.toSignedMeasure - π.toSignedMeasure).totalVariation Set.univ ≤
        δ + 2 * min (d * δ) (π Set.univ) := by
  intro ρ δ
  have hSt : IsFiniteMeasure (pathStartLaw B) := isFiniteMeasure_of_le _ hA
  have hBk : IsFiniteMeasure (pathBackwardLaw B) := isFiniteMeasure_of_le _ hB
  have hMass : (pathForwardLaw B) Set.univ = δ + (pathBackwardLaw B) Set.univ := by
    have h := congrArg (fun m : Measure X => m Set.univ) (pathBank_boundary B).1
    simpa only [Measure.fst_univ,Measure.add_apply] using h
  have hFw : IsFiniteMeasure (pathForwardLaw B) :=
    ⟨hMass ▸ ENNReal.add_lt_top.mpr ⟨measure_lt_top (pathStartLaw B) _,measure_lt_top _ _⟩⟩
  have hFin : IsFiniteMeasure ρ := by
    change IsFiniteMeasure (π - pathBackwardLaw B + pathForwardLaw B)
    infer_instance
  refine ⟨hFin,?_⟩
  obtain ⟨hF,hS⟩ := flipPhysicalPaths_marginals π B hB
  change ρ.fst = _ at hF
  change ρ.snd = _ at hS
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hF,add_comm]
    exact (add_le_add_left hA _).trans_eq (Measure.sub_add_cancel_of_le hπA)
  · rw [hS,add_comm]
    exact (add_le_add_left hD _).trans_eq (Measure.sub_add_cancel_of_le hπD)
  · change ∀ᵐ p ∂(π - pathBackwardLaw B + pathForwardLaw B), R p.1 p.2
    have hAbs : (π - pathBackwardLaw B) ≪ π := Measure.absolutelyContinuous_of_le Measure.sub_le
    have hLeft : ∀ᵐ p ∂(π - pathBackwardLaw B), R p.1 p.2 := hAbs.ae_le hRπ
    exact ae_add_measure_iff.mpr ⟨hLeft,hRF⟩
  · have h := congrArg (fun m : Measure X => m Set.univ) hF
    simpa only [Measure.fst_univ,Measure.add_apply] using h
  · have he := Measure.toSignedMeasure_congr (Measure.sub_add_cancel_of_le hB)
    rw [Measure.toSignedMeasure_add] at he
    have hSigned : ρ.toSignedMeasure - π.toSignedMeasure =
        (pathForwardLaw B).toSignedMeasure - (pathBackwardLaw B).toSignedMeasure := by
      change (π - pathBackwardLaw B + pathForwardLaw B).toSignedMeasure - π.toSignedMeasure = _
      rw [Measure.toSignedMeasure_add,← he]
      abel
    rw [hSigned]
    calc
      _ ≤ (pathForwardLaw B + pathBackwardLaw B) Set.univ :=
        signed_sub_variation_le _ _ Set.univ
      _ = δ + 2 * (pathBackwardLaw B) Set.univ := by rw [Measure.add_apply,hMass]; ring
      _ ≤ _ := by
        have hb : (pathBackwardLaw B) Set.univ ≤ min (d * δ) (π Set.univ) :=
          le_min (pathBank_backward_cap B d hCap) (hB Set.univ)
        gcongr

#print axioms flipPhysicalPaths_certificate

#print axioms flipPhysicalPaths_marginals
#print axioms pathBank_boundary
#print axioms pathBank_backward_cap
end InvariantsUniversality.Transport.SharpRepair


open MeasureTheory
open scoped ENNReal BigOperators ProbabilityTheory

namespace InvariantsUniversality.Transport.SharpRepair

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def backwardTagRead (z : TaggedNode X Y × TaggedNode X Y) : X × Y := (z.2.2.1,z.1.2.2)

def backwardTagCut (s : Set (X × Y)) : Set (TaggedNode X Y × TaggedNode X Y) :=
  backwardTagRead ⁻¹' s ∩ {z | z.1.1 = true}

theorem measurable_backwardTagRead : Measurable (backwardTagRead (X:=X) (Y:=Y)) :=
  ((measurable_fst.comp measurable_snd).comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_snd).comp measurable_fst)

theorem measurableSet_backwardTagCut {s : Set (X × Y)} (hs : MeasurableSet s) :
    MeasurableSet (backwardTagCut s) :=
  (measurable_backwardTagRead hs).inter ((measurable_fst.comp measurable_fst) (measurableSet_singleton true))

theorem bipartiteFlow_backwardCut (x₀ : X) (y₀ : Y) (σ π : Measure (X × Y))
    {s : Set (X × Y)} (hs : MeasurableSet s) :
    directedBipartiteFlow x₀ y₀ σ π (backwardTagCut s) = π s := by
  rw [directedBipartiteFlow,Measure.add_apply,
    Measure.map_apply (measurable_forwardTag x₀ y₀) (measurableSet_backwardTagCut hs),
    Measure.map_apply (measurable_reverseTag x₀ y₀) (measurableSet_backwardTagCut hs)]
  have hF : forwardTag x₀ y₀ ⁻¹' backwardTagCut s = ∅ := by
    ext z
    simp [backwardTagCut,forwardTag]
  have hR : reverseTag x₀ y₀ ⁻¹' backwardTagCut s = s := by
    ext z
    simp [backwardTagCut,backwardTagRead,reverseTag]
  rw [hF,hR,measure_empty,zero_add]

private def backwardSlot (k : ℕ) : Fin k ↪ Fin (2*k+1) where
  toFun i := ⟨2*i.val+1,by omega⟩
  inj' := fun i j h => Fin.ext (by have he := congrArg Fin.val h; change 2*i.val+1 = 2*j.val+1 at he; omega)

omit [MeasurableSpace X] [MeasurableSpace Y] in
private theorem readTaggedWord_backwardSlot (k : ℕ) (i : Fin k)
    (w : TraceHistory (TaggedNode X Y) (2*k+1)) :
    backwardTagRead (traceAdjacent (2*k+1) (backwardSlot k i) w) =
      pathBwd k i (readTaggedWord k w) := by
  have hi : (backwardSlot k i).castSucc = yAddress k i.castSucc := Fin.ext rfl
  have hj : (backwardSlot k i).succ = xAddress k i.succ := Fin.ext (by
    change 2*i.val+1+1 = 2*(i.val+1)
    omega)
  simp only [traceAdjacent,backwardTagRead,pathBwd,readTaggedWord,hi,hj]

private theorem measure_word_bank_backwardSlot (k : ℕ) (i : Fin k)
    (η : Measure (TraceHistory (TaggedNode X Y) (2*k+1)))
    (hTag : ∀ᵐ w ∂η, (traceVertex (2*k+1) (backwardSlot k i).castSucc w).1 = true)
    {s : Set (X × Y)} (hs : MeasurableSet s) :
    ((η.map (readTaggedWord k)).map (pathBwd k i)) s =
      (η.map (traceAdjacent (2*k+1) (backwardSlot k i))) (backwardTagCut s) := by
  rw [Measure.map_map (measurable_pathBwd k i) (measurable_readTaggedWord k),
    Measure.map_apply ((measurable_pathBwd k i).comp (measurable_readTaggedWord k)) hs,
    Measure.map_apply (measurable_traceAdjacent _ _) (measurableSet_backwardTagCut hs)]
  apply measure_congr
  filter_upwards [hTag] with w hw
  apply propext
  change pathBwd k i (readTaggedWord k w) ∈ s ↔
    backwardTagRead (traceAdjacent (2*k+1) (backwardSlot k i) w) ∈ s ∧
      (traceVertex (2*k+1) (backwardSlot k i).castSucc w).1 = true
  rw [readTaggedWord_backwardSlot,hw]
  simp

variable [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]

set_option maxHeartbeats 1000000 in
/-- The actual unshortened typed word bank has its whole backward-edge
law bounded by the original subplan. This accounts for every occurrence
and does not replace the full history by sampled endpoints. -/
theorem directed_typed_bank_backward_le
    (x₀ : X) (y₀ : Y) (σ π : Measure (X × Y)) [IsFiniteMeasure σ] [IsFiniteMeasure π]
    (R : X → Y → Prop) (hR : MeasurableSet {z : X × Y | R z.1 z.2})
    (hs : ∀ᵐ z ∂σ, R z.1 z.2) (hp : ∀ᵐ z ∂π, R z.1 z.2)
    (η : (n : ℕ) → Measure (TraceHistory (TaggedNode X Y) (n+1)))
    (hη : let γ := directedBipartiteFlow x₀ y₀ σ π
      ∀ n, η n ≤ traceExit γ.condKernel (directedAcceptance γ) (γ.fst - directedCommon γ) n)
    (hStart : ∀ k, ∀ᵐ w ∂η (2*k), (traceFirst (2*k+1) w).1 = false) :
    pathBackwardLaw (fun k => (η (2*k)).map (readTaggedWord k)) ≤ π := by
  let γ := directedBipartiteFlow x₀ y₀ σ π
  let B (k : ℕ) := (η (2*k)).map (readTaggedWord k)
  have hFlow : ∀ᵐ z ∂γ, taggedEdge R z := bipartite_flow_supported R hR x₀ y₀ σ π hs hp
  have hTags (k : ℕ) (i : Fin k) : ∀ᵐ w ∂η (2*k),
      (traceVertex (2*k+1) (backwardSlot k i).castSucc w).1 = true := by
    have hSup : ∀ᵐ w ∂η (2*k), traceSupported {z | taggedEdge R z} (2*k+1) w :=
      (directed_exiting_histories_supported γ hFlow (2*k)).filter_mono
        (Measure.absolutelyContinuous_of_le (hη (2*k))).ae_le
    filter_upwards [hSup,hStart k] with w hw he
    have hPa := traceTagged_parity R (2*k+1) w hw he (backwardSlot k i).castSucc
    have hOdd : (backwardSlot k i).castSucc.val % 2 = 1 := by
      change (2*i.val+1) % 2 = 1
      omega
    rw [hOdd] at hPa
    exact hPa
  change pathBackwardLaw B ≤ π
  apply Measure.le_iff.mpr
  intro s hs
  let U := backwardTagCut s
  let a (n : ℕ) := ∑ j : Fin (n+1), ((η n).map (traceAdjacent (n+1) j)) U
  have hrow (k : ℕ) :
      (∑ i : Fin k, ((B k).map (pathBwd k i)) s) ≤ a (2*k) := by
    calc
      _ = ∑ i : Fin k, ((η (2*k)).map (traceAdjacent (2*k+1) (backwardSlot k i))) U := by
        exact Finset.sum_congr rfl (fun i _ => measure_word_bank_backwardSlot k i (η (2*k)) (hTags k i) hs)
      _ = ∑ i ∈ (Finset.univ.map (backwardSlot k)), ((η (2*k)).map (traceAdjacent (2*k+1) i)) U :=
        (Finset.sum_map Finset.univ (backwardSlot k)
          (fun j : Fin (2*k+1) => ((η (2*k)).map (traceAdjacent (2*k+1) j)) U)).symm
      _ ≤ a (2*k) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  calc
    pathBackwardLaw B s = ∑' k, ∑ i : Fin k, ((B k).map (pathBwd k i)) s := by
      rw [pathBackwardLaw,Measure.sum_apply _ hs]
      exact tsum_congr (fun k => Measure.finsetSum_apply _ _ _)
    _ ≤ ∑' k, a (2*k) := ENNReal.tsum_le_tsum hrow
    _ ≤ ∑' n, a n := by
      rw [← tsum_even_add_odd (f:=a) ENNReal.summable ENNReal.summable]
      exact le_add_right le_rfl
    _ = departingEdgeOccupation η U := by
      rw [departingEdgeOccupation,Measure.sum_apply _ (measurableSet_backwardTagCut hs)]
      exact (tsum_congr (fun n => Measure.finsetSum_apply _ _ _)).symm
    _ ≤ γ U := directed_selected_exit_edges_le γ η hη U
    _ = π s := bipartiteFlow_backwardCut x₀ y₀ σ π hs

#print axioms directed_typed_bank_backward_le
end InvariantsUniversality.Transport.SharpRepair


open MeasureTheory Set
open scoped ENNReal

namespace InvariantsUniversality.Transport.SharpRepair

variable {Z : Type*} [MeasurableSpace Z]

/-- If both directed marginals fit a common budget, removing their
common part leaves each directed residual inside the opposing unused
budget. This is an inequality of actual measures. -/
theorem meet_residual_le_budget_residual (ρ σ a : Measure Z) [IsFiniteMeasure ρ]
    [IsFiniteMeasure σ] (hρ : ρ ≤ a) (hσ : σ ≤ a) :
    ρ - (ρ ⊓ σ) ≤ a - σ := by
  have hc : IsFiniteMeasure (ρ ⊓ σ) := isFiniteMeasure_of_le ρ inf_le_left
  have hResidual : a - σ + σ = a := Measure.sub_add_cancel_of_le hσ
  apply Measure.le_iff.mpr
  intro s hs
  have hb : ρ s - (a - σ) s ≤ (ρ ⊓ σ) s := by
    rw [Measure.inf_apply hs]
    apply le_sInf
    rintro _ ⟨t,rfl⟩
    have hCover : (t ∩ s) ∪ (tᶜ ∩ s) = s := by
      ext z
      by_cases hz : z ∈ t <;> simp [hz]
    have hMin : ρ s ≤ ρ (t ∩ s) + σ (tᶜ ∩ s) + (a - σ) s := by
      calc
        _ ≤ ρ (t ∩ s) + ρ (tᶜ ∩ s) := by
          have hu := measure_union_le (μ:=ρ) (t ∩ s) (tᶜ ∩ s)
          rw [hCover] at hu
          exact hu
        _ ≤ ρ (t ∩ s) + a (tᶜ ∩ s) := add_le_add_right (hρ _) _
        _ = ρ (t ∩ s) + ((a - σ) (tᶜ ∩ s) + σ (tᶜ ∩ s)) := by
          rw [← Measure.add_apply,hResidual]
        _ ≤ ρ (t ∩ s) + σ (tᶜ ∩ s) + (a - σ) s := by
          rw [add_comm ((a - σ) (tᶜ ∩ s)),← add_assoc]
          exact add_le_add_right (measure_mono inter_subset_right) _
    exact tsub_le_iff_right.mpr hMin
  rw [Measure.sub_apply hs inf_le_left]
  exact tsub_le_iff_right.mpr (by simpa [add_comm] using tsub_le_iff_right.mp hb)

#print axioms meet_residual_le_budget_residual
end InvariantsUniversality.Transport.SharpRepair


open MeasureTheory
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.SharpRepair

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def liftLeft (y₀ : Y) (x : X) : TaggedNode X Y := (false,x,y₀)
def liftRight (x₀ : X) (y : Y) : TaggedNode X Y := (true,x₀,y)

theorem measurable_liftLeft (y₀ : Y) : Measurable (liftLeft (X:=X) y₀) :=
  measurable_const.prodMk (measurable_id.prodMk measurable_const)

theorem measurable_liftRight (x₀ : X) : Measurable (liftRight (Y:=Y) x₀) :=
  measurable_const.prodMk (measurable_const.prodMk measurable_id)

noncomputable def taggedBudget (x₀ : X) (y₀ : Y) (a : Measure X) (b : Measure Y) :
    Measure (TaggedNode X Y) := a.map (liftLeft y₀) + b.map (liftRight x₀)

theorem bipartiteFlow_fst_eq_budget (x₀ : X) (y₀ : Y) (σ π : Measure (X × Y)) :
    (directedBipartiteFlow x₀ y₀ σ π).fst = taggedBudget x₀ y₀ σ.fst π.snd := by
  unfold directedBipartiteFlow taggedBudget
  change (σ.map (forwardTag x₀ y₀) + π.map (reverseTag x₀ y₀)).map Prod.fst = _
  rw [Measure.map_add _ _ measurable_fst,Measure.map_map measurable_fst (measurable_forwardTag x₀ y₀),
    Measure.map_map measurable_fst (measurable_reverseTag x₀ y₀)]
  congr 1
  · change σ.map (liftLeft y₀ ∘ Prod.fst) = (σ.map Prod.fst).map (liftLeft y₀)
    rw [Measure.map_map (measurable_liftLeft y₀) measurable_fst]
  · change π.map (liftRight x₀ ∘ Prod.snd) = (π.map Prod.snd).map (liftRight x₀)
    rw [Measure.map_map (measurable_liftRight x₀) measurable_snd]

theorem bipartiteFlow_snd_eq_budget (x₀ : X) (y₀ : Y) (σ π : Measure (X × Y)) :
    (directedBipartiteFlow x₀ y₀ σ π).snd = taggedBudget x₀ y₀ π.fst σ.snd := by
  unfold directedBipartiteFlow taggedBudget
  change (σ.map (forwardTag x₀ y₀) + π.map (reverseTag x₀ y₀)).map Prod.snd = _
  rw [Measure.map_add _ _ measurable_snd,Measure.map_map measurable_snd (measurable_forwardTag x₀ y₀),
    Measure.map_map measurable_snd (measurable_reverseTag x₀ y₀),add_comm]
  congr 1
  · change π.map (liftLeft y₀ ∘ Prod.fst) = (π.map Prod.fst).map (liftLeft y₀)
    rw [Measure.map_map (measurable_liftLeft y₀) measurable_fst]
  · change σ.map (liftRight x₀ ∘ Prod.snd) = (σ.map Prod.snd).map (liftRight x₀)
    rw [Measure.map_map (measurable_liftRight x₀) measurable_snd]

theorem taggedBudget_mono (x₀ : X) (y₀ : Y) {a a' : Measure X} {b b' : Measure Y}
    (ha : a ≤ a') (hb : b ≤ b') : taggedBudget x₀ y₀ a b ≤ taggedBudget x₀ y₀ a' b' :=
  add_le_add (Measure.map_mono ha (measurable_liftLeft y₀)) (Measure.map_mono hb (measurable_liftRight x₀))

def leftRead (z : TaggedNode X Y) : X := z.2.1
def rightRead (z : TaggedNode X Y) : Y := z.2.2

theorem measurable_leftRead : Measurable (leftRead (X:=X) (Y:=Y)) := measurable_fst.comp measurable_snd
theorem measurable_rightRead : Measurable (rightRead (X:=X) (Y:=Y)) := measurable_snd.comp measurable_snd

private theorem taggedBudget_left_apply (x₀ : X) (y₀ : Y) (a : Measure X) (b : Measure Y)
    (s : Set X) (hs : MeasurableSet s) :
    taggedBudget x₀ y₀ a b (leftRead ⁻¹' s ∩ leftTag X Y) = a s := by
  have hMe : MeasurableSet (leftRead ⁻¹' s ∩ leftTag X Y) :=
    (measurable_leftRead hs).inter measurable_leftTag
  rw [taggedBudget,Measure.add_apply,Measure.map_apply (measurable_liftLeft y₀) hMe,
    Measure.map_apply (measurable_liftRight x₀) hMe]
  have ha : liftLeft y₀ ⁻¹' (leftRead ⁻¹' s ∩ leftTag X Y) = s := by
    ext z
    simp [liftLeft,leftRead,leftTag]
  have hb : liftRight x₀ ⁻¹' (leftRead ⁻¹' s ∩ leftTag X Y) = ∅ := by
    ext z
    simp [liftRight,leftTag]
  rw [ha,hb,measure_empty,add_zero]

private theorem taggedBudget_right_apply (x₀ : X) (y₀ : Y) (a : Measure X) (b : Measure Y)
    (s : Set Y) (hs : MeasurableSet s) :
    taggedBudget x₀ y₀ a b (rightRead ⁻¹' s ∩ (leftTag X Y)ᶜ) = b s := by
  have hMe : MeasurableSet (rightRead ⁻¹' s ∩ (leftTag X Y)ᶜ) :=
    (measurable_rightRead hs).inter measurable_leftTag.compl
  rw [taggedBudget,Measure.add_apply,Measure.map_apply (measurable_liftLeft y₀) hMe,
    Measure.map_apply (measurable_liftRight x₀) hMe]
  have ha : liftLeft y₀ ⁻¹' (rightRead ⁻¹' s ∩ (leftTag X Y)ᶜ) = ∅ := by
    ext z
    simp [liftLeft,leftTag]
  have hb : liftRight x₀ ⁻¹' (rightRead ⁻¹' s ∩ (leftTag X Y)ᶜ) = s := by
    ext z
    simp [liftRight,rightRead,leftTag]
  rw [ha,hb,measure_empty,zero_add]

/-- Reading either side of a common-budget residual removes exactly that
side's old physical marginal; the extra tag coordinates have no cost. -/
theorem taggedBudget_residual_reads (x₀ : X) (y₀ : Y) (a : Measure X) (b : Measure Y)
    (a' : Measure X) (b' : Measure Y) [IsFiniteMeasure a'] [IsFiniteMeasure b']
    (ha : a' ≤ a) (hb : b' ≤ b) :
    (((taggedBudget x₀ y₀ a b - taggedBudget x₀ y₀ a' b').restrict (leftTag X Y)).map leftRead =
      a - a') ∧
    (((taggedBudget x₀ y₀ a b - taggedBudget x₀ y₀ a' b').restrict (leftTag X Y)ᶜ).map rightRead =
      b - b') := by
  have hB := taggedBudget_mono x₀ y₀ ha hb
  have : IsFiniteMeasure (taggedBudget x₀ y₀ a' b') := by unfold taggedBudget; infer_instance
  constructor
  · ext s hs
    rw [Measure.map_apply measurable_leftRead hs,Measure.restrict_apply (measurable_leftRead hs),
      Measure.sub_apply ((measurable_leftRead hs).inter measurable_leftTag) hB,
      taggedBudget_left_apply _ _ _ _ _ hs,taggedBudget_left_apply _ _ _ _ _ hs,
      Measure.sub_apply hs ha]
  · ext s hs
    rw [Measure.map_apply measurable_rightRead hs,Measure.restrict_apply (measurable_rightRead hs),
      Measure.sub_apply ((measurable_rightRead hs).inter measurable_leftTag.compl) hB,
      taggedBudget_right_apply _ _ _ _ _ hs,taggedBudget_right_apply _ _ _ _ _ hs,
      Measure.sub_apply hs hb]

/-- The two declared budgets of all selected left-to-right terminating
paths follow from the original physical prior inequalities. -/
theorem bipartite_residual_endpoint_budgets (x₀ : X) (y₀ : Y)
    (σ π : Measure (X × Y)) [IsFiniteMeasure σ] [IsFiniteMeasure π]
    (a : Measure X) (b : Measure Y) (hσX : σ.fst ≤ a) (hπX : π.fst ≤ a)
    (hσY : σ.snd ≤ b) (hπY : π.snd ≤ b)
    (μ ν : Measure (TaggedNode X Y)) :
    let γ := directedBipartiteFlow x₀ y₀ σ π
    μ ≤ (γ.fst - directedCommon γ).restrict (leftTag X Y) →
    ν ≤ (γ.snd - directedCommon γ).restrict (leftTag X Y)ᶜ →
    μ.map leftRead ≤ a - π.fst ∧ ν.map rightRead ≤ b - π.snd := by
  intro γ hμ hν
  let c := taggedBudget x₀ y₀ a b
  have ho : γ.fst ≤ c := by
    change (directedBipartiteFlow x₀ y₀ σ π).fst ≤ _
    rw [bipartiteFlow_fst_eq_budget]
    exact taggedBudget_mono _ _ hσX hπY
  have hi : γ.snd ≤ c := by
    change (directedBipartiteFlow x₀ y₀ σ π).snd ≤ _
    rw [bipartiteFlow_snd_eq_budget]
    exact taggedBudget_mono _ _ hπX hσY
  have hO := meet_residual_le_budget_residual γ.fst γ.snd c ho hi
  have hI := meet_residual_le_budget_residual γ.snd γ.fst c hi ho
  rw [inf_comm] at hI
  constructor
  · suffices h : ((c - γ.snd).restrict (leftTag X Y)).map leftRead = a - π.fst from
      (Measure.map_mono (hμ.trans (Measure.restrict_mono (fun _ hx => hx) hO))
        measurable_leftRead).trans_eq h
    rw [show γ.snd = (directedBipartiteFlow x₀ y₀ σ π).snd from rfl,bipartiteFlow_snd_eq_budget]
    exact (taggedBudget_residual_reads x₀ y₀ a b π.fst σ.snd hπX hσY).1
  · suffices h : ((c - γ.fst).restrict (leftTag X Y)ᶜ).map rightRead = b - π.snd from
      (Measure.map_mono (hν.trans (Measure.restrict_mono (fun _ hx => hx) hI))
        measurable_rightRead).trans_eq h
    rw [show γ.fst = (directedBipartiteFlow x₀ y₀ σ π).fst from rfl,bipartiteFlow_fst_eq_budget]
    exact (taggedBudget_residual_reads x₀ y₀ a b σ.fst π.snd hσX hπY).2

#print axioms bipartite_residual_endpoint_budgets
end InvariantsUniversality.Transport.SharpRepair


open MeasureTheory Set Filter PiNat
open scoped Classical ENNReal Topology

namespace InvariantsUniversality.Transport.SharpRepair

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]

private abbrev CodePrefix (n : ℕ) := Fin n → ℕ

private def codeCylinder {n : ℕ} (p : CodePrefix n) : Set (ℕ → ℕ) :=
  {b | ∀ i : Fin n, b i = p i}

private def extendCode {n : ℕ} (p : CodePrefix n) (k : ℕ) : CodePrefix (n+1) :=
  Fin.lastCases k p

private theorem codeCylinder_step {n : ℕ} (p : CodePrefix n) :
    codeCylinder p = ⋃ k, codeCylinder (extendCode p k) := by
  ext b
  constructor
  · intro hb
    refine mem_iUnion.mpr ⟨b n,?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => simp [extendCode]
    | cast i => simpa [extendCode] using hb i
  · intro hb
    obtain ⟨k,hk⟩ := mem_iUnion.mp hb
    intro i
    simpa [extendCode] using hk i.castSucc

private def prefixImage (f : (ℕ → ℕ) → X) {n : ℕ} (p : CodePrefix n) : Set X :=
  f '' codeCylinder p

omit [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem prefixImage_step (f : (ℕ → ℕ) → X) {n : ℕ} (p : CodePrefix n) :
    prefixImage f p = ⋃ k, prefixImage f (extendCode p k) := by
  unfold prefixImage
  rw [codeCylinder_step, image_iUnion]

private noncomputable def branchEnvelope (μ : Measure X) (f : (ℕ → ℕ) → X)
    {n : ℕ} (p : CodePrefix n) : Set X :=
  toMeasurable μ (prefixImage f p) ∩ closure (prefixImage f p)

omit [T2Space X] in
private theorem measurable_branchEnvelope (μ : Measure X) (f : (ℕ → ℕ) → X)
    {n : ℕ} (p : CodePrefix n) : MeasurableSet (branchEnvelope μ f p) :=
  (measurableSet_toMeasurable _ _).inter isClosed_closure.measurableSet

omit [T2Space X] [OpensMeasurableSpace X] in
private theorem prefixImage_subset_branchEnvelope (μ : Measure X) (f : (ℕ → ℕ) → X)
    {n : ℕ} (p : CodePrefix n) : prefixImage f p ⊆ branchEnvelope μ f p :=
  subset_inter (subset_toMeasurable _ _) subset_closure

private def missingBranch (μ : Measure X) (f : (ℕ → ℕ) → X)
    {n : ℕ} (p : CodePrefix n) : Set X :=
  branchEnvelope μ f p \ ⋃ k, branchEnvelope μ f (extendCode p k)

omit [T2Space X] in
private theorem measurable_missingBranch (μ : Measure X) (f : (ℕ → ℕ) → X)
    {n : ℕ} (p : CodePrefix n) : MeasurableSet (missingBranch μ f p) :=
  (measurable_branchEnvelope μ f p).diff (MeasurableSet.iUnion fun k => measurable_branchEnvelope μ f (extendCode p k))

omit [T2Space X] in
private theorem null_missingBranch (μ : Measure X) [IsFiniteMeasure μ] (f : (ℕ → ℕ) → X)
    {n : ℕ} (p : CodePrefix n) : μ (missingBranch μ f p) = 0 := by
  let B := missingBranch μ f p
  have hB : MeasurableSet B := measurable_missingBranch μ f p
  have h1 : B ⊆ toMeasurable μ (prefixImage f p) :=
    fun _ hx => hx.1.1
  have h2 : prefixImage f p ∩ B = ∅ := by
    apply Set.disjoint_iff_inter_eq_empty.mp
    refine Set.disjoint_left.mpr (fun x hx hxB => hxB.2 ?_)
    rw [prefixImage_step] at hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨k,prefixImage_subset_branchEnvelope μ f _ hk⟩
  change μ B = 0
  rw [← inter_eq_right.mpr h1,Measure.measure_toMeasurable_inter hB (measure_ne_top _ _),
    h2,measure_empty]

/-- For every finite Borel law a continuous Baire image has nested Borel
inner and outer representatives with null difference. The proof uses
minimal measurable envelopes of the countable tree of cylinders. -/
theorem continuous_baire_range_borel_core (μ : Measure X) [IsFiniteMeasure μ]
    (f : (ℕ → ℕ) → X) (hf : Continuous f) :
    ∃ B E : Set X, MeasurableSet B ∧ MeasurableSet E ∧
      B ⊆ Set.range f ∧ Set.range f ⊆ E ∧ μ (E \ B) = 0 := by
  let emptyCode : CodePrefix 0 := fun i => Fin.elim0 i
  let E := branchEnvelope μ f emptyCode
  let N : Set X := ⋃ n, ⋃ p : CodePrefix n, missingBranch μ f p
  have hN : MeasurableSet N :=
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun p => measurable_missingBranch μ f p
  have hNNull : μ N = 0 := by
    exact measure_iUnion_null (fun n => measure_iUnion_null (fun p => null_missingBranch μ f p))
  refine ⟨E \ N,E,(measurable_branchEnvelope μ f _).diff hN,
    measurable_branchEnvelope μ f _,?_,?_,?_⟩
  · intro x hx
    have hnext (n : ℕ) (p : CodePrefix n) (hp : x ∈ branchEnvelope μ f p) :
        ∃ k, x ∈ branchEnvelope μ f (extendCode p k) := by
      by_contra! hbad
      apply hx.2
      exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨p,hp,fun hu => by
        obtain ⟨k,hk⟩ := mem_iUnion.mp hu
        exact hbad k hk⟩⟩
    let Good (n : ℕ) := {p : CodePrefix n // x ∈ branchEnvelope μ f p}
    let next (n : ℕ) (p : Good n) : Good (n+1) :=
      ⟨extendCode p.val (Classical.choose (hnext n p.val p.property)),
        Classical.choose_spec (hnext n p.val p.property)⟩
    let ps : (n : ℕ) → Good n := Nat.rec ⟨emptyCode,hx.1⟩ next
    let b (n : ℕ) := (ps (n+1)).val (Fin.last n)
    have hb (n : ℕ) : ∀ i : Fin n, (ps n).val i = b i.val := by
      induction n with
      | zero => intro i; exact Fin.elim0 i
      | succ n ih =>
        intro i
        induction i using Fin.lastCases with
        | last => rfl
        | cast i =>
          change extendCode (ps n).val _ i.castSucc = _
          simpa [extendCode] using ih i
    have hclos (n : ℕ) : x ∈ closure (f '' cylinder b n) := by
      have hEq : codeCylinder (ps n).val = cylinder b n := by
        ext y
        rw [mem_cylinder_iff]
        exact ⟨fun h i hi => (h ⟨i,hi⟩).trans (hb n ⟨i,hi⟩),
          fun h i => (h i.val i.isLt).trans (hb n i).symm⟩
      rw [← hEq]
      exact (ps n).property.2
    refine ⟨b,?_⟩
    by_contra hn
    obtain ⟨U,V,hU,hV,hu,hv,hUV⟩ := t2_separation hn
    let : MetricSpace (ℕ → ℕ) := metricSpaceNatNat
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hf.continuousAt.preimage_mem_nhds (hU.mem_nhds hu))
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hsub : f '' cylinder b n ⊆ Vᶜ := by
      rintro _ ⟨y,hy,rfl⟩
      refine fun hyv => (Set.disjoint_left.mp hUV) (hball ?_) hyv
      exact (mem_cylinder_iff_dist_le.mp hy).trans_lt hn
    exact (closure_minimal hsub hV.isClosed_compl (hclos n)) hv
  · rintro _ ⟨b,rfl⟩
    apply prefixImage_subset_branchEnvelope μ f emptyCode
    exact ⟨b,fun i => Fin.elim0 i,rfl⟩
  · exact measure_mono_null (fun _ hx => by
      by_contra h
      exact hx.2 ⟨hx.1,h⟩) hNNull

/-- Descriptive analytic sets are universally measurable for finite
Borel measures, in the stronger form explicitly returning a Borel subset
and superset. -/
theorem analytic_borel_core (μ : Measure X) [IsFiniteMeasure μ] {s : Set X}
    (hs : AnalyticSet s) :
    ∃ B E : Set X, MeasurableSet B ∧ MeasurableSet E ∧ B ⊆ s ∧ s ⊆ E ∧ μ (E \ B) = 0 := by
  rw [AnalyticSet] at hs
  rcases hs with rfl|⟨f,hf,rfl⟩
  · exact ⟨∅,∅,MeasurableSet.empty,MeasurableSet.empty,Subset.rfl,Subset.rfl,by simp⟩
  · exact continuous_baire_range_borel_core μ f hf

theorem analytic_nullMeasurableSet (μ : Measure X) [IsFiniteMeasure μ] {s : Set X}
    (hs : AnalyticSet s) : NullMeasurableSet s μ := by
  obtain ⟨B,E,hB,_,hBs,hsE,hNull⟩ := analytic_borel_core μ hs
  have hAvoid : ∀ᵐ x ∂μ, x ∉ E \ B := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hNull
  refine ⟨B,hB,?_⟩
  filter_upwards [hAvoid] with x hx
  exact propext ⟨fun hxS => Classical.byContradiction (fun hxB => hx ⟨hsE hxS,hxB⟩),fun h => hBs h⟩

/-- A law carried by an analytic relation is carried by a Borel subset
of that same relation, not merely a Borel proxy in the ambient space. -/
theorem analytic_borel_carrier (μ : Measure X) [IsFiniteMeasure μ] {s : Set X}
    (hs : AnalyticSet s) (hFull : μ sᶜ = 0) :
    ∃ B : Set X, MeasurableSet B ∧ B ⊆ s ∧ μ Bᶜ = 0 := by
  obtain ⟨B,E,hB,_,hBs,hsE,hNull⟩ := analytic_borel_core μ hs
  refine ⟨B,hB,hBs,measure_mono_null ?_ (measure_union_null hFull hNull)⟩
  intro x hx
  by_cases h : x ∈ s
  · exact Or.inr ⟨hsE h,hx⟩
  · exact Or.inl h

/-- One literal Borel subrelation simultaneously agrees with the analytic
relation for every member of a prescribed countable finite-law bank.
This allows the finitely many original coordinate tests at each path
length to be performed on the same Borel relation. -/
theorem analytic_common_borel_core {I : Type*} [Countable I]
    (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)] {s : Set X} (hs : AnalyticSet s) :
    ∃ B : Set X, MeasurableSet B ∧ B ⊆ s ∧ ∀ i, μ i (s \ B) = 0 := by
  classical
  have he (i : I) : ∃ B : Set X, MeasurableSet B ∧ B ⊆ s ∧ μ i (s \ B) = 0 := by
    obtain ⟨B,E,hB,_,hBs,hsE,hNull⟩ := analytic_borel_core (μ i) hs
    exact ⟨B,hB,hBs,measure_mono_null (s:=s \ B) (t:=E \ B) (fun _ h => ⟨hsE h.1,h.2⟩) hNull⟩
  choose B hB hBs hN using he
  refine ⟨⋃ i, B i,MeasurableSet.iUnion hB,Set.iUnion_subset hBs,fun i => ?_⟩
  exact measure_mono_null (s:=s \ ⋃ j, B j) (t:=s \ B i)
    (fun _ hx => ⟨hx.1,fun hb => hx.2 (mem_iUnion.mpr ⟨i,hb⟩)⟩) (hN i)

#print axioms analytic_common_borel_core

#print axioms analytic_nullMeasurableSet
#print axioms analytic_borel_carrier

#print axioms analytic_borel_core
end InvariantsUniversality.Transport.SharpRepair


open MeasureTheory
open scoped ENNReal BigOperators ProbabilityTheory

namespace InvariantsUniversality.Transport.SharpRepair

private theorem measure_sum_even_of_odd_zero {Z : Type*} [MeasurableSpace Z]
    (μ : ℕ → Measure Z) (h : ∀ k, μ (2*k+1) = 0) :
    Measure.sum (fun k => μ (2*k)) = Measure.sum μ := by
  ext s hs
  rw [Measure.sum_apply _ hs,Measure.sum_apply _ hs]
  have he := tsum_even_add_odd (f := fun n => μ n s) ENNReal.summable ENNReal.summable
  simpa [h] using he

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem pathBank_start_read (η : (n : ℕ) → Measure (TraceHistory (TaggedNode X Y) (n+1)))
    (hOdd : ∀ k, η (2*k+1) = 0) :
    pathStartLaw (fun k => (η (2*k)).map (readTaggedWord k)) =
      (Measure.sum (fun n => (η n).map (traceFirst (n+1)))).map leftRead := by
  rw [pathStartLaw,Measure.map_sum measurable_leftRead.aemeasurable]
  let μ (n : ℕ) := ((η n).map (traceFirst (n+1))).map leftRead
  have hμ (k : ℕ) : μ (2*k+1) = 0 := by
    change ((η (2*k+1)).map (traceFirst _)).map leftRead = 0
    simp [hOdd]
  change _ = Measure.sum μ
  rw [← measure_sum_even_of_odd_zero μ hμ]
  congr 1
  funext k
  change ((η (2*k)).map (readTaggedWord k)).map (fun w => w.1 0) =
    ((η (2*k)).map (traceFirst _)).map leftRead
  rw [Measure.map_map (g := fun w : (Fin (k+1) → X) × (Fin (k+1) → Y) => w.1 0)
    ((measurable_pi_apply 0).comp measurable_fst) (measurable_readTaggedWord k),
    Measure.map_map measurable_leftRead (measurable_traceFirst _)]
  congr 1
  funext w
  exact (readTaggedWord_endpoints k w).1

private theorem pathBank_end_read (η : (n : ℕ) → Measure (TraceHistory (TaggedNode X Y) (n+1)))
    (hOdd : ∀ k, η (2*k+1) = 0) :
    pathEndLaw (fun k => (η (2*k)).map (readTaggedWord k)) =
      (Measure.sum (fun n => (η n).map (traceLast (n+1)))).map rightRead := by
  rw [pathEndLaw,Measure.map_sum measurable_rightRead.aemeasurable]
  let μ (n : ℕ) := ((η n).map (traceLast (n+1))).map rightRead
  have hμ (k : ℕ) : μ (2*k+1) = 0 := by
    change ((η (2*k+1)).map (traceLast _)).map rightRead = 0
    simp [hOdd]
  change _ = Measure.sum μ
  rw [← measure_sum_even_of_odd_zero μ hμ]
  congr 1
  funext k
  change ((η (2*k)).map (readTaggedWord k)).map (fun w => w.2 (Fin.last k)) =
    ((η (2*k)).map (traceLast _)).map rightRead
  rw [Measure.map_map (g := fun w : (Fin (k+1) → X) × (Fin (k+1) → Y) => w.2 (Fin.last k))
    ((measurable_pi_apply (Fin.last k)).comp measurable_snd) (measurable_readTaggedWord k),
    Measure.map_map measurable_rightRead (measurable_traceLast _)]
  congr 1
  funext w
  exact (readTaggedWord_endpoints k w).2

variable [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]

set_option maxHeartbeats 1100000 in
/-- Complete unshortened honest physical path accounting for a fixed
Borel relation. Both endpoints and backward incidences are the actual
projected laws of the selected histories. -/
theorem directed_raw_path_account (R : X → Y → Prop)
    (hR : MeasurableSet {z : X × Y | R z.1 z.2})
    (x₀ : X) (y₀ : Y) (σ π : Measure (X × Y)) [IsFiniteMeasure σ] [IsFiniteMeasure π]
    (a : Measure X) (b : Measure Y)
    (hσX : σ.fst ≤ a) (hσY : σ.snd ≤ b) (hπX : π.fst ≤ a) (hπY : π.snd ≤ b)
    (hs : ∀ᵐ z ∂σ, R z.1 z.2) (hp : ∀ᵐ z ∂π, R z.1 z.2) :
    ∃ B : PhysicalPathBank X Y, pathStartLaw B Set.univ = σ Set.univ - π Set.univ ∧
      pathStartLaw B ≤ a - π.fst ∧ pathEndLaw B ≤ b - π.snd ∧ pathBackwardLaw B ≤ π ∧
      ∀ k, ∀ᵐ w ∂B k, (∀ i : Fin (k+1), R (w.1 i) (w.2 i)) ∧
        (∀ i : Fin k, R (w.1 i.succ) (w.2 i.castSucc)) := by
  let γ := directedBipartiteFlow x₀ y₀ σ π
  let L := leftTag X Y
  obtain ⟨η,hDom,hCross,hOdd,hMass,hWord⟩ :=
    directed_physical_word_bank_realized R hR x₀ y₀ σ π hs hp
  let B (k : ℕ) := (η (2*k)).map (readTaggedWord k)
  have hCross' (n : ℕ) :
      ∀ᵐ w ∂η n, traceFirst (n+1) w ∈ L ∧ traceLast (n+1) w ∉ L :=
    (hCross n).mono (fun _ hw => ⟨hw.1,fun he => Bool.noConfusion (hw.2.symm.trans he)⟩)
  obtain ⟨hStart,hEnd⟩ := directed_cut_selected_endpoint_budgets γ L measurable_leftTag η hDom hCross'
  obtain ⟨hA,hD⟩ := bipartite_residual_endpoint_budgets x₀ y₀ σ π a b hσX hπX hσY hπY _ _ hStart hEnd
  have hBack := directed_typed_bank_backward_le x₀ y₀ σ π R hR hs hp η hDom
    (fun k => (hCross (2*k)).mono (fun _ hw => hw.1))
  refine ⟨B,(pathBank_start_mass B).trans hMass,?_,?_,hBack,hWord⟩
  · exact (pathBank_start_read η hOdd).le.trans hA
  · exact (pathBank_end_read η hOdd).le.trans hD

/-- The full fixed-input unshortened path account for an analytic
relation. Universal measurability is used only to choose a real Borel
carrier inside the relation for the two given forward/backward laws. -/
theorem directed_raw_path_account_analytic [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [OpensMeasurableSpace (X × Y)]
    (S : Set (X × Y)) (hS : AnalyticSet S)
    (x₀ : X) (y₀ : Y) (σ π : Measure (X × Y)) [IsFiniteMeasure σ] [IsFiniteMeasure π]
    (a : Measure X) (b : Measure Y)
    (hσX : σ.fst ≤ a) (hσY : σ.snd ≤ b) (hπX : π.fst ≤ a) (hπY : π.snd ≤ b)
    (hs : ∀ᵐ z ∂σ, z ∈ S) (hp : ∀ᵐ z ∂π, z ∈ S) :
    ∃ B : PhysicalPathBank X Y, pathStartLaw B Set.univ = σ Set.univ - π Set.univ ∧
      pathStartLaw B ≤ a - π.fst ∧ pathEndLaw B ≤ b - π.snd ∧ pathBackwardLaw B ≤ π ∧
      ∀ k, ∀ᵐ w ∂B k, (∀ i : Fin (k+1), (w.1 i,w.2 i) ∈ S) ∧
        (∀ i : Fin k, (w.1 i.succ,w.2 i.castSucc) ∈ S) := by
  have hFull : (σ + π) Sᶜ = 0 := ae_iff.mp (ae_add_measure_iff.mpr ⟨hs,hp⟩)
  obtain ⟨T,hT,hTS,hFull'⟩ := analytic_borel_carrier (σ+π) hS hFull
  have hBoth : ∀ᵐ z ∂(σ+π), z ∈ T := ae_iff.mpr hFull'
  have hT' : MeasurableSet {z : X × Y | (z.1,z.2) ∈ T} := by simpa using hT
  obtain ⟨B,hMass,hA,hD,hB,hGood⟩ := directed_raw_path_account
    (fun x y => (x,y) ∈ T) hT' x₀ y₀ σ π a b hσX hσY hπX hπY
      (ae_add_measure_iff.mp hBoth).1 (ae_add_measure_iff.mp hBoth).2
  refine ⟨B,hMass,hA,hD,hB,fun k => ?_⟩
  exact (hGood k).mono (fun _ h => ⟨fun i => hTS (h.1 i),fun i => hTS (h.2 i)⟩)

#print axioms directed_raw_path_account_analytic

#print axioms directed_raw_path_account
end InvariantsUniversality.Transport.SharpRepair




open scoped Classical

namespace InvariantsUniversality.Transport.SharpRepair

variable {X Y : Type*}

/-- Reverse edges of a list of forward edge slots. The slots need not
be distinct, and multiplicity is part of the list. -/
def pathBackward : List (X × Y) → List (X × Y)
  | [] => []
  | [_] => []
  | u :: v :: ps => (v.1,u.2) :: pathBackward (v :: ps)

def pathFirst (p : List (X × Y)) : Option X := p.head?.map Prod.fst

def pathLast (p : List (X × Y)) : Option Y := p.getLast?.map Prod.snd

def IsAlternating (R : X → Y → Prop) (p : List (X × Y)) : Prop :=
  p ≠ [] ∧ (∀ e ∈ p, R e.1 e.2) ∧ (∀ e ∈ pathBackward p, R e.1 e.2)

def IsShortcutFree (R : X → Y → Prop) (p : List (X × Y)) : Prop :=
  ∀ l u m v r, p = l ++ (u :: (m ++ (v :: r))) → ¬ R u.1 v.2

private theorem pathBackward_sublist_prefix (p q : List (X × Y)) :
    (pathBackward q).Sublist (pathBackward (p ++ q)) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases hp : p ++ q with
    | nil => simpa [hp,pathBackward] using ih
    | cons b r =>
      rw [List.cons_append,hp,pathBackward]
      exact (hp ▸ ih).cons _

private theorem pathBackward_merge_no_prefix (u v : X × Y) (r : List (X × Y)) :
    pathBackward ((u.1,v.2) :: r) = pathBackward (v :: r) := by
  cases r <;> rfl

private theorem pathBackward_keep_shortcut (l m r : List (X × Y)) (u v : X × Y) :
    (pathBackward (l ++ ((u.1,v.2) :: r))).Sublist
      (pathBackward (l ++ (u :: (m ++ (v :: r))))) := by
  induction l with
  | nil =>
    simp only [List.nil_append,pathBackward_merge_no_prefix]
    simpa only [List.cons_append,List.nil_append] using
      (pathBackward_sublist_prefix (u :: m) (v :: r))
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [List.cons_append,List.nil_append,pathBackward]
      exact ih.cons_cons _
    | cons b l =>
      simp only [List.cons_append,pathBackward]
      exact ih.cons_cons _

private theorem pathFirst_keep_shortcut (l m r : List (X × Y)) (u v : X × Y) :
    pathFirst (l ++ ((u.1,v.2) :: r)) = pathFirst (l ++ (u :: (m ++ (v :: r)))) := by
  cases l <;> rfl

private theorem pathLast_keep_shortcut (l m r : List (X × Y)) (u v : X × Y) :
    pathLast (l ++ ((u.1,v.2) :: r)) = pathLast (l ++ (u :: (m ++ (v :: r)))) := by
  unfold pathLast
  rw [List.getLast?_append_cons l,List.getLast?_append_cons l]
  change (((u.1,v.2) :: r).getLast?).map Prod.snd =
    (((u :: m) ++ (v :: r)).getLast?).map Prod.snd
  rw [List.getLast?_append_cons]
  cases r <;> rfl

/-- Deleting a shortcut preserves both actual endpoints and deletes,
without identifying or creating, backwards edges with multiplicities. -/
theorem path_compress_one (R : X → Y → Prop) (l m r : List (X × Y)) (u v : X × Y)
    (h : IsAlternating R (l ++ (u :: (m ++ (v :: r))))) (hs : R u.1 v.2) :
    let p := l ++ (u :: (m ++ (v :: r)))
    let q := l ++ ((u.1,v.2) :: r)
    IsAlternating R q ∧ pathFirst q = pathFirst p ∧ pathLast q = pathLast p ∧
      (pathBackward q).Sublist (pathBackward p) ∧ q.length < p.length := by
  have hBack := pathBackward_keep_shortcut l m r u v
  refine ⟨⟨by simp,?_,?_⟩,pathFirst_keep_shortcut l m r u v,pathLast_keep_shortcut l m r u v,
    hBack,?_⟩
  · intro w hw
    rw [List.mem_append,List.mem_cons] at hw
    rcases hw with hw|he|hw
    · exact h.2.1 _ (List.mem_append_left _ hw)
    · exact he.symm ▸ hs
    · exact h.2.1 _ (by simp [hw])
  · exact fun w hw => h.2.2 _ (hBack.subset hw)
  · simp only [List.length_append,List.length_cons]
    omega

/-- The exact shortcut-free path retaining physical endpoints and a
sublist of the original backwards edges. -/
theorem path_compress (R : X → Y → Prop) (p : List (X × Y)) (h : IsAlternating R p) :
    ∃ q, IsAlternating R q ∧ IsShortcutFree R q ∧
      pathFirst q = pathFirst p ∧ pathLast q = pathLast p ∧
      (pathBackward q).Sublist (pathBackward p) ∧ q.length ≤ p.length := by
  classical
  let Good (n : ℕ) := ∃ q : List (X × Y), q.length = n ∧ IsAlternating R q ∧
    pathFirst q = pathFirst p ∧ pathLast q = pathLast p ∧ (pathBackward q).Sublist (pathBackward p)
  have he : ∃ n, Good n := ⟨p.length,p,rfl,h,rfl,rfl,List.Sublist.refl _⟩
  obtain ⟨q,hq,hQ,hF,hL,hBack⟩ := Nat.find_spec he
  have hlen : q.length ≤ p.length :=
    hq.symm ▸ Nat.find_min' he ⟨p,rfl,h,rfl,rfl,List.Sublist.refl _⟩
  refine ⟨q,hQ,?_,hF,hL,hBack,hlen⟩
  intro l u m v r hsplit hshortcut
  let w := l ++ ((u.1,v.2) :: r)
  have hcompress := path_compress_one R l m r u v (hsplit ▸ hQ) hshortcut
  change IsAlternating R w ∧ pathFirst w = pathFirst (l ++ (u :: (m ++ (v :: r)))) ∧
    pathLast w = pathLast (l ++ (u :: (m ++ (v :: r)))) ∧
    (pathBackward w).Sublist (pathBackward (l ++ (u :: (m ++ (v :: r))))) ∧
    w.length < (l ++ (u :: (m ++ (v :: r)))).length at hcompress
  rw [← hsplit] at hcompress
  have goodW : Good w.length := ⟨w,rfl,hcompress.1,hcompress.2.1.trans hF,
    hcompress.2.2.1.trans hL,hcompress.2.2.2.1.trans hBack⟩
  exact (not_le_of_gt (hq ▸ hcompress.2.2.2.2)) (Nat.find_min' he goodW)

#print axioms path_compress_one
#print axioms path_compress
end InvariantsUniversality.Transport.SharpRepair





open MeasureTheory
open scoped Classical

namespace InvariantsUniversality.Transport.SharpRepair

variable {A I T X Y X' Y' : Type*}

private theorem measurable_countable_branch [MeasurableSpace A] [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I] [MeasurableSpace T]
    (f : A → I) (hf : Measurable f) (g : I → A → T) (hg : ∀ i, Measurable (g i)) :
    Measurable (fun a => g (f a) a) := by
  intro s hs
  have he : (fun a => g (f a) a) ⁻¹' s =
      ⋃ i, (f ⁻¹' {i}) ∩ ((g i) ⁻¹' s) := by
    ext a
    constructor
    · exact fun ha => Set.mem_iUnion.mpr ⟨f a,rfl,ha⟩
    · intro ha
      obtain ⟨i,hi,hga⟩ := Set.mem_iUnion.mp ha
      change f a = i at hi
      change g (f a) a ∈ s
      rw [hi]
      exact hga
  rw [he]
  exact MeasurableSet.iUnion fun i => (hf (measurableSet_singleton i)).inter (hg i hs)

def pairMap (f : X → X') (g : Y → Y') (z : X × Y) : X' × Y' := (f z.1,g z.2)

private theorem pathBackward_pairMap (f : X → X') (g : Y → Y') (p : List (X × Y)) :
    pathBackward (p.map (pairMap f g)) = (pathBackward p).map (pairMap f g) := by
  induction p using List.brecOn with
  | _ p ih =>
    cases p with
    | nil => rfl
    | cons u p =>
      cases p with
      | nil => rfl
      | cons v p =>
        change (f v.1,g u.2) :: pathBackward ((v :: p).map (pairMap f g)) =
          (f v.1,g u.2) :: (pathBackward (v :: p)).map (pairMap f g)
        congr 1
        exact ih.1

private theorem shortcutFree_pairMap (R : X' → Y' → Prop) (f : X → X') (g : Y → Y')
    (p : List (X × Y)) (h : IsShortcutFree (fun x y => R (f x) (g y)) p) :
    IsShortcutFree R (p.map (pairMap f g)) := by
  intro l u m v r hp huv
  obtain ⟨l',s,hs,_,hs'⟩ := List.map_eq_append_iff.mp hp
  obtain ⟨u',s',hu,hu',ht⟩ := List.map_eq_cons_iff.mp hs'
  obtain ⟨m',t,hm,_,ht'⟩ := List.map_eq_append_iff.mp ht
  obtain ⟨v',r',hv,hv',_⟩ := List.map_eq_cons_iff.mp ht'
  apply h l' u' m' v' r' (by rw [hs,hu,hm,hv])
  have hx : f u'.1 = u.1 := congrArg Prod.fst hu'
  have hy : g v'.2 = v.2 := congrArg Prod.snd hv'
  exact hx.symm ▸ hy.symm ▸ huv

private theorem alternating_pairMap_iff (R : X' → Y' → Prop) (f : X → X') (g : Y → Y')
    (p : List (X × Y)) :
    IsAlternating R (p.map (pairMap f g)) ↔ IsAlternating (fun x y => R (f x) (g y)) p := by
  unfold IsAlternating
  rw [pathBackward_pairMap]
  constructor
  · rintro ⟨hN,hF,hB⟩
    refine ⟨fun he => hN (by simp [he]),?_,?_⟩
    · exact fun e he => hF _ (List.mem_map.mpr ⟨e,he,rfl⟩)
    · exact fun e he => hB _ (List.mem_map.mpr ⟨e,he,rfl⟩)
  · rintro ⟨hN,hF,hB⟩
    refine ⟨fun he => hN (List.map_eq_nil_iff.mp he),?_,?_⟩
    · intro e he
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
      exact hF w hw
    · intro e he
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
      exact hB w hw

private theorem pathFirst_pairMap (f : X → X') (g : Y → Y') (p : List (X × Y)) :
    pathFirst (p.map (pairMap f g)) = (pathFirst p).map f := by
  cases p <;> rfl

private theorem pathLast_pairMap (f : X → X') (g : Y → Y') (p : List (X × Y)) :
    pathLast (p.map (pairMap f g)) = (pathLast p).map g := by
  simp [pathLast,List.getLast?_map,Option.map_map,pairMap,Function.comp_def]

private def diagonalIndices (n : ℕ) : List (Fin (n+1) × Fin (n+1)) := List.ofFn (fun i => (i,i))

private noncomputable def shortcutTemplate (n : ℕ) (A : Fin (n+1) → Fin (n+1) → Bool) :
    List (Fin (n+1) × Fin (n+1)) :=
  if h : IsAlternating (fun i j => A i j = true) (diagonalIndices n) then
    Classical.choose (path_compress _ _ h)
  else diagonalIndices n

private theorem shortcutTemplate_spec (n : ℕ) (A : Fin (n+1) → Fin (n+1) → Bool)
    (h : IsAlternating (fun i j => A i j = true) (diagonalIndices n)) :
    let q := shortcutTemplate n A
    let p := diagonalIndices n
    IsAlternating (fun i j => A i j = true) q ∧ IsShortcutFree (fun i j => A i j = true) q ∧
    pathFirst q = pathFirst p ∧ pathLast q = pathLast p ∧
    (pathBackward q).Sublist (pathBackward p) ∧ q.length ≤ p.length := by
  unfold shortcutTemplate
  rw [dite_eq_left h]
  exact Classical.choose_spec (path_compress _ _ h)

variable [MeasurableSpace X] [MeasurableSpace Y]

abbrev PairInput (n : ℕ) (X Y : Type*) := (Fin (n+1) → X) × (Fin (n+1) → Y)

private noncomputable def testedAdjacency (n : ℕ) (R : X → Y → Prop) (z : PairInput n X Y)
    (i j : Fin (n+1)) : Bool :=
  if R (z.1 i) (z.2 j) then true else false

private theorem measurable_testedAdjacency (n : ℕ) (R : X → Y → Prop)
    (hR : MeasurableSet {z : X × Y | R z.1 z.2}) : Measurable (testedAdjacency n R) := by
  refine Measurable.of_eval (fun i => Measurable.of_eval (fun j => ?_))
  have hMe : Measurable (fun z : PairInput n X Y => (z.1 i,z.2 j)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
  exact Measurable.ite (hMe hR) measurable_const measurable_const

omit [MeasurableSpace X] [MeasurableSpace Y] in
private theorem diagonalIndices_map (n : ℕ) (z : PairInput n X Y) :
    (diagonalIndices n).map (pairMap z.1 z.2) = List.ofFn (fun i => (z.1 i,z.2 i)) := by
  simp [diagonalIndices,List.map_ofFn,pairMap,Function.comp_def]

/-- Exact Borel shortcut-free shortening monitored by any observable that
is measurable at each fixed path length. No analytic choice over
arbitrary paths: only a finite collection of Boolean incidence templates. -/
theorem measurable_path_compress_observable_provenance (n : ℕ) (R : X → Y → Prop)
    (hR : MeasurableSet {z : X × Y | R z.1 z.2}) [MeasurableSpace T]
    (observe : (k : ℕ) → (Fin k → X × Y) → T) (hObs : ∀ k, Measurable (observe k)) :
    ∃ F : PairInput n X Y → T, Measurable F ∧
      ∀ z : PairInput n X Y,
        let p := List.ofFn (fun i => (z.1 i,z.2 i))
        IsAlternating R p →
        ∃ (q : List (X × Y)) (ids : List (Fin (n+1) × Fin (n+1))),
          q = ids.map (pairMap z.1 z.2) ∧ IsAlternating R q ∧ IsShortcutFree R q ∧
          pathFirst q = pathFirst p ∧ pathLast q = pathLast p ∧
          (pathBackward q).Sublist (pathBackward p) ∧ q.length ≤ p.length ∧
          F z = observe q.length q.get := by
  let obs (A : Fin (n+1) → Fin (n+1) → Bool) (z : PairInput n X Y) :=
    let q := shortcutTemplate n A
    observe q.length (fun i => pairMap z.1 z.2 (q.get i))
  let F (z : PairInput n X Y) := obs (testedAdjacency n R z) z
  refine ⟨F,measurable_countable_branch _ (measurable_testedAdjacency n R hR) obs ?_,?_⟩
  · intro A
    apply (hObs _).comp
    refine Measurable.of_eval fun i => ?_
    exact ((measurable_pi_apply _).comp measurable_fst).prodMk
      ((measurable_pi_apply _).comp measurable_snd)
  · intro z p hP
    let A := testedAdjacency n R z
    have he : (fun i j => A i j = true) = (fun i j => R (z.1 i) (z.2 j)) := by
      funext i j
      by_cases h : R (z.1 i) (z.2 j) <;> simp [A,testedAdjacency,h]
    have hI : IsAlternating (fun i j => A i j = true) (diagonalIndices n) := by
      rw [he,← alternating_pairMap_iff,diagonalIndices_map]
      exact hP
    have hQ := shortcutTemplate_spec n A hI
    let q₀ := shortcutTemplate n A
    let q := q₀.map (pairMap z.1 z.2)
    change IsAlternating (fun i j => A i j = true) q₀ ∧ IsShortcutFree (fun i j => A i j = true) q₀ ∧
      pathFirst q₀ = pathFirst (diagonalIndices n) ∧ pathLast q₀ = pathLast (diagonalIndices n) ∧
      (pathBackward q₀).Sublist (pathBackward (diagonalIndices n)) ∧ q₀.length ≤ (diagonalIndices n).length at hQ
    rw [he] at hQ
    have hp : (diagonalIndices n).map (pairMap z.1 z.2) = p := diagonalIndices_map n z
    refine ⟨q,q₀,rfl,(alternating_pairMap_iff R z.1 z.2 q₀).mpr hQ.1,
      shortcutFree_pairMap R z.1 z.2 q₀ hQ.2.1,?_,?_,?_,?_,?_⟩
    · rw [← hp,pathFirst_pairMap,pathFirst_pairMap,hQ.2.2.1]
    · rw [← hp,pathLast_pairMap,pathLast_pairMap,hQ.2.2.2.1]
    · rw [← hp,pathBackward_pairMap,pathBackward_pairMap]
      exact hQ.2.2.2.2.1.map _
    · rw [← hp,List.length_map,List.length_map]
      exact hQ.2.2.2.2.2
    · change observe q₀.length (fun i => pairMap z.1 z.2 (q₀.get i)) = observe q.length q.get
      let t : Σ k, Fin k → X × Y := ⟨q₀.length,fun i => pairMap z.1 z.2 (q₀.get i)⟩
      have hqq : List.equivSigmaTuple.symm t = q := by
        change List.ofFn (fun i => pairMap z.1 z.2 (q₀.get i)) = q
        rw [← Function.comp_def,← List.map_ofFn,List.ofFn_get]
      have heq : t = List.equivSigmaTuple q := by
        calc
          _ = List.equivSigmaTuple (List.equivSigmaTuple.symm t) :=
            (List.equivSigmaTuple.apply_symm_apply t).symm
          _ = List.equivSigmaTuple q := congrArg List.equivSigmaTuple hqq
      exact congrArg (fun v : Σ k, Fin k → X × Y => observe v.1 v.2) heq

omit [MeasurableSpace X] [MeasurableSpace Y] in
private theorem shortcutFree_pairMap_pull (R : X' → Y' → Prop) (f : X → X') (g : Y → Y')
    (p : List (X × Y)) (h : IsShortcutFree R (p.map (pairMap f g))) :
    IsShortcutFree (fun x y => R (f x) (g y)) p := by
  intro l u m v r he huv
  apply h (l.map (pairMap f g)) (pairMap f g u) (m.map (pairMap f g))
    (pairMap f g v) (r.map (pairMap f g)) ?_ huv
  rw [he]
  simp only [List.map_append,List.map_cons]

/-- With an analytic relation the finite shortcut table is still
jointly Borel in the input word up to its given finite input law.
The shortened path is shortcut-free in the *original* relation,
because every potential shortcut joins two original physical slots. -/
theorem analytic_path_compress_observable
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [OpensMeasurableSpace (X × Y)] (n : ℕ) (S : Set (X × Y)) (hS : AnalyticSet S)
    (P : Measure (PairInput n X Y)) [IsFiniteMeasure P]
    (hGood : ∀ᵐ z ∂P, IsAlternating (fun x y => (x,y) ∈ S)
      (List.ofFn (fun i => (z.1 i,z.2 i))))
    [MeasurableSpace T] (observe : (k : ℕ) → (Fin k → X × Y) → T)
    (hObs : ∀ k, Measurable (observe k)) :
    ∃ F : PairInput n X Y → T, Measurable F ∧
      ∀ᵐ z ∂P,
        let p := List.ofFn (fun i => (z.1 i,z.2 i))
        ∃ q : List (X × Y), IsAlternating (fun x y => (x,y) ∈ S) q ∧
          IsShortcutFree (fun x y => (x,y) ∈ S) q ∧ pathFirst q = pathFirst p ∧
          pathLast q = pathLast p ∧ (pathBackward q).Sublist (pathBackward p) ∧
          q.length ≤ p.length ∧ F z = observe q.length q.get := by
  let pair (ij : Fin (n+1) × Fin (n+1)) (z : PairInput n X Y) : X × Y := (z.1 ij.1,z.2 ij.2)
  have hMe (ij : Fin (n+1) × Fin (n+1)) : Measurable (pair ij) :=
    ((measurable_pi_apply ij.1).comp measurable_fst).prodMk
      ((measurable_pi_apply ij.2).comp measurable_snd)
  let Q (ij : Fin (n+1) × Fin (n+1)) := P.map (pair ij)
  have hFin (ij : Fin (n+1) × Fin (n+1)) : IsFiniteMeasure (Q ij) := by
    change IsFiniteMeasure (P.map (pair ij))
    infer_instance
  obtain ⟨B,hB,hBs,hNull⟩ := analytic_common_borel_core Q hS
  have hAll : ∀ᵐ z ∂P, ∀ ij : Fin (n+1) × Fin (n+1), pair ij z ∈ S ↔ pair ij z ∈ B := by
    apply ae_all_iff.mpr
    intro ij
    have hAvoid : ∀ᵐ w ∂Q ij, w ∉ S \ B := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_mem_eq] using hNull ij
    have hh : ∀ᵐ z ∂P, pair ij z ∉ S \ B := ae_of_ae_map (hMe ij).aemeasurable hAvoid
    exact hh.mono (fun z hz => ⟨fun hs => Classical.byContradiction (fun hb => hz ⟨hs,hb⟩),
      fun hb => hBs hb⟩)
  have hB' : MeasurableSet {z : X × Y | (z.1,z.2) ∈ B} := by simpa using hB
  obtain ⟨F,hF,hq⟩ := measurable_path_compress_observable_provenance n (fun x y => (x,y) ∈ B)
    hB' observe hObs
  refine ⟨F,hF,?_⟩
  filter_upwards [hGood,hAll] with z hz hEquiv
  let p := List.ofFn (fun i => (z.1 i,z.2 i))
  have hRel : (fun i j => (z.1 i,z.2 j) ∈ S) = (fun i j => (z.1 i,z.2 j) ∈ B) :=
    funext (fun i => funext (fun j => propext (hEquiv (i,j))))
  have hp : IsAlternating (fun x y => (x,y) ∈ B) p := by
    have hd : (diagonalIndices n).map (pairMap z.1 z.2) = p := diagonalIndices_map n z
    have hpS : IsAlternating (fun x y => (x,y) ∈ S) p := hz
    rw [← hd] at hpS ⊢
    apply (alternating_pairMap_iff (fun x y => (x,y) ∈ B) z.1 z.2 _).mpr
    rw [← hRel]
    exact (alternating_pairMap_iff (fun x y => (x,y) ∈ S) z.1 z.2 _).mp hpS
  obtain ⟨q,ids,hid,hqB,hsB,hFirst,hLast,hBackward,hLen,hObsEq⟩ := hq z hp
  refine ⟨q,?_,?_,hFirst,hLast,hBackward,hLen,hObsEq⟩
  · rw [hid]
    apply (alternating_pairMap_iff (fun x y => (x,y) ∈ S) z.1 z.2 ids).mpr
    rw [hRel]
    apply (alternating_pairMap_iff (fun x y => (x,y) ∈ B) z.1 z.2 ids).mp
    rw [← hid]
    exact hqB
  · have hi : IsShortcutFree (fun i j => (z.1 i,z.2 j) ∈ B) ids :=
      shortcutFree_pairMap_pull _ z.1 z.2 ids (hid ▸ hsB)
    rw [hid]
    exact shortcutFree_pairMap _ z.1 z.2 ids (hRel.symm ▸ hi)

#print axioms analytic_path_compress_observable

#print axioms measurable_path_compress_observable_provenance
end InvariantsUniversality.Transport.SharpRepair



open Set MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.SharpRepair

variable {I : Type*} {W : I → Type*} [∀ i, MeasurableSpace (W i)]

theorem measurableSet_sigma_iff {s : Set (Σ i, W i)} :
    MeasurableSet s ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s) := by
  change MeasurableSet[⨅ i, MeasurableSpace.map (Sigma.mk i) _] s ↔ _
  exact MeasurableSpace.measurableSet_iInf

theorem measurable_sigma_mk_local (i : I) : Measurable (Sigma.mk i : W i → Σ i, W i) :=
  fun _ hs => measurableSet_sigma_iff.mp hs i

theorem measurableEmbedding_sigma_mk_local (i : I) :
    MeasurableEmbedding (Sigma.mk i : W i → Σ i, W i) := by
  have hinj : Function.Injective (Sigma.mk i : W i → Σ i, W i) := fun x y h => eq_of_heq (Sigma.mk.inj h).2
  refine ⟨hinj,measurable_sigma_mk_local i,?_⟩
  intro t ht
  apply measurableSet_sigma_iff.mpr
  intro j
  by_cases h : j = i
  · subst j
    rwa [hinj.preimage_image]
  · have he : Sigma.mk j ⁻¹' Sigma.mk i '' t = ∅ := by
      ext x
      constructor
      · rintro ⟨y,_,hy⟩
        exact False.elim (h (congrArg Sigma.fst hy).symm)
      · simp
    rw [he]
    exact MeasurableSet.empty

theorem measurable_from_sigma_local {B : Type*} [MeasurableSpace B] (f : (Σ i, W i) → B)
    (hf : ∀ i, Measurable (f ∘ Sigma.mk i)) : Measurable f := by
  intro s hs
  exact measurableSet_sigma_iff.mpr (fun i => hf i hs)

theorem sigma_measure_components [Countable I] (P : Measure (Σ i, W i)) :
    Measure.sum (fun i => (P.comap (Sigma.mk i)).map (Sigma.mk i)) = P := by
  have he (i : I) : (P.comap (Sigma.mk i)).map (Sigma.mk i) = P.restrict (range (Sigma.mk i)) :=
    (measurableEmbedding_sigma_mk_local i).map_comap P
  have hd : Pairwise (Function.onFun Disjoint (fun i : I => range (Sigma.mk i : W i → Σ i, W i))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨x,rfl⟩ ⟨y,hy⟩
    exact hij (congrArg Sigma.fst hy).symm
  have hc : (⋃ i : I, range (Sigma.mk i : W i → Σ i, W i)) = univ := by
    ext z
    exact ⟨fun _ => trivial,fun _ => mem_iUnion.mpr ⟨z.1,⟨z.2,by cases z; rfl⟩⟩⟩
  simp_rw [he,← Measure.restrict_iUnion hd (fun i => (measurableEmbedding_sigma_mk_local i).measurableSet_range),
    hc,Measure.restrict_univ]

theorem sigma_lintegral_components [Countable I] (P : Measure (Σ i, W i))
    (f : (Σ i, W i) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂P = ∑' i, ∫⁻ w, f (Sigma.mk i w) ∂P.comap (Sigma.mk i) := by
  conv_lhs => rw [← sigma_measure_components P,lintegral_sum_measure]
  exact tsum_congr fun i => lintegral_map hf (measurable_sigma_mk_local i)

#print axioms sigma_measure_components
#print axioms sigma_lintegral_components
end InvariantsUniversality.Transport.SharpRepair


open MeasureTheory Set
open scoped ENNReal BigOperators

namespace InvariantsUniversality.Transport.SharpRepair

variable {X Y : Type*}

theorem pathBackward_ofFn (n : ℕ) (word : Fin (n+1) → X × Y) :
    pathBackward (List.ofFn word) = List.ofFn (fun i : Fin n => ((word i.succ).1,(word i.castSucc).2)) := by
  induction n with
  | zero => simp [List.ofFn_succ,pathBackward]
  | succ n ih =>
    let tail (i : Fin (n+1)) := word i.succ
    have ht : List.ofFn tail = tail 0 :: List.ofFn (fun i : Fin n => tail i.succ) :=
      List.ofFn_succ
    have hw : List.ofFn word = word 0 :: List.ofFn tail := List.ofFn_succ
    rw [hw,ht,pathBackward,← ht,ih tail,List.ofFn_succ]
    congr 1

theorem pathBackward_indicator_sublist {p q : List (X × Y)} (h : (pathBackward q).Sublist (pathBackward p))
    (s : Set (X × Y)) :
    ((pathBackward q).map (s.indicator (1 : X × Y → ℝ≥0∞))).sum ≤
      ((pathBackward p).map (s.indicator (1 : X × Y → ℝ≥0∞))).sum := by
  generalize hp : pathBackward p = p' at *
  generalize hq : pathBackward q = q' at *
  clear hp hq p q
  induction h with
  | slnil => simp
  | cons a h ih =>
    simpa only [List.map_cons,List.sum_cons] using ih.trans (le_add_left le_rfl)
  | cons_cons a h ih =>
    simpa only [List.map_cons,List.sum_cons] using add_le_add_right ih (s.indicator 1 a)

variable [MeasurableSpace X] [MeasurableSpace Y]

abbrev PackedPath (X Y : Type*) := Σ k : ℕ, Fin k → X × Y

def splitPackedWord (k : ℕ) (w : Fin k → X × Y) : (Fin k → X) × (Fin k → Y) :=
  (fun i => (w i).1,fun i => (w i).2)

theorem measurable_splitPackedWord (k : ℕ) : Measurable (splitPackedWord (X:=X) (Y:=Y) k) :=
  (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
    (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))

noncomputable def packedPathBank (Q : Measure (PackedPath X Y)) : PhysicalPathBank X Y :=
  fun n => (Q.comap (Sigma.mk (n+1))).map (splitPackedWord (n+1))

noncomputable def packedBackwardScore (s : Set (X × Y)) (p : PackedPath X Y) : ℝ≥0∞ :=
  ((pathBackward (List.ofFn p.2)).map (s.indicator 1)).sum

omit [MeasurableSpace X] [MeasurableSpace Y] in
private theorem packedBackwardScore_succ (n : ℕ) (s : Set (X × Y)) (w : Fin (n+1) → X × Y) :
    packedBackwardScore s ⟨n+1,w⟩ =
      ∑ i : Fin n, (s.indicator 1 (pathBwd n i (splitPackedWord (n+1) w))) := by
  unfold packedBackwardScore
  rw [pathBackward_ofFn,List.map_ofFn,List.sum_ofFn]
  rfl

theorem measurable_packedBackwardScore (s : Set (X × Y)) (hs : MeasurableSet s) :
    Measurable (packedBackwardScore s) := by
  apply measurable_from_sigma_local
  intro n
  cases n with
  | zero =>
    convert (measurable_const : Measurable (fun _ : Fin 0 → X × Y => (0 : ℝ≥0∞))) using 1
    funext w
    simp [packedBackwardScore,pathBackward]
  | succ n =>
    have he : packedBackwardScore s ∘ Sigma.mk (n+1) =
        fun w : Fin (n+1) → X × Y =>
          ∑ i : Fin n, (s.indicator 1 (pathBwd n i (splitPackedWord (n+1) w))) :=
      funext (packedBackwardScore_succ n s)
    rw [he]
    exact Finset.measurable_fun_sum _ (fun i _ =>
      (measurable_const.indicator hs).comp ((measurable_pathBwd n i).comp (measurable_splitPackedWord _)))

/-- Summing actual backward pushforwards of the decoded length fibres
is precisely integrating the physical backward counting function. -/
theorem packedPathBank_backward_eval (Q : Measure (PackedPath X Y))
    (s : Set (X × Y)) (hs : MeasurableSet s) :
    pathBackwardLaw (packedPathBank Q) s = ∫⁻ z, packedBackwardScore s z ∂Q := by
  rw [sigma_lintegral_components Q _ (measurable_packedBackwardScore s hs),
    tsum_eq_zero_add' ENNReal.summable]
  have h0 : (∫⁻ w : Fin 0 → X × Y, packedBackwardScore s ⟨0,w⟩ ∂Q.comap (Sigma.mk 0)) = 0 := by
    simp [packedBackwardScore,pathBackward]
  rw [h0,zero_add,pathBackwardLaw,Measure.sum_apply _ hs]
  apply tsum_congr
  intro n
  simp only [Measure.finsetSum_apply,packedBackwardScore_succ,packedPathBank]
  have hm (i : Fin n) : Measurable (fun w : Fin (n+1) → X × Y =>
      (s.indicator (1 : X × Y → ℝ≥0∞)) (pathBwd n i (splitPackedWord (n+1) w))) :=
    (measurable_const.indicator hs).comp ((measurable_pathBwd n i).comp (measurable_splitPackedWord _))
  rw [lintegral_finsetSum Finset.univ (fun i _ => hm i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.map_map (measurable_pathBwd n i) (measurable_splitPackedWord _),
    Measure.map_apply ((measurable_pathBwd n i).comp (measurable_splitPackedWord _)) hs]
  exact (lintegral_indicator_one (((measurable_pathBwd n i).comp (measurable_splitPackedWord _)) hs)).symm

#print axioms pathBackward_ofFn
#print axioms packedPathBank_backward_eval

def packedStart (x₀ : X) : PackedPath X Y → X
  | ⟨0,_⟩ => x₀
  | ⟨_+1,w⟩ => (w 0).1

def packedEnd (y₀ : Y) : PackedPath X Y → Y
  | ⟨0,_⟩ => y₀
  | ⟨n+1,w⟩ => (w (Fin.last n)).2

theorem measurable_packedStart (x₀ : X) : Measurable (packedStart (Y:=Y) x₀) :=
  measurable_from_sigma_local _ fun
    | 0 => measurable_const
    | _+1 => measurable_fst.comp (measurable_pi_apply _)

theorem measurable_packedEnd (y₀ : Y) : Measurable (packedEnd (X:=X) y₀) :=
  measurable_from_sigma_local _ fun
    | 0 => measurable_const
    | _+1 => measurable_snd.comp (measurable_pi_apply _)

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem pathFirst_ofFn (n : ℕ) (w : Fin (n+1) → X × Y) :
    pathFirst (List.ofFn w) = some (w 0).1 := by
  rw [List.ofFn_succ]
  rfl

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem pathLast_ofFn (n : ℕ) (w : Fin (n+1) → X × Y) :
    pathLast (List.ofFn w) = some (w (Fin.last n)).2 := by
  unfold pathLast
  rw [List.getLast?_eq_getLast_of_ne_nil (mt List.ofFn_eq_nil_iff.1 (Nat.succ_ne_zero _)),
    List.getLast_ofFn_succ]
  rfl

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem packedEndpoints_of_ne_nil (q : List (X × Y)) (hq : q ≠ [])
    (x₀ : X) (y₀ : Y) :
    some (packedStart x₀ ⟨q.length,q.get⟩) = pathFirst q ∧
      some (packedEnd y₀ ⟨q.length,q.get⟩) = pathLast q := by
  have hp (k : ℕ) (w : Fin k → X × Y) (hk : k ≠ 0) :
      some (packedStart x₀ ⟨k,w⟩) = pathFirst (List.ofFn w) ∧
        some (packedEnd y₀ ⟨k,w⟩) = pathLast (List.ofFn w) := by
    cases k with
    | zero => exact False.elim (hk rfl)
    | succ n => exact ⟨(pathFirst_ofFn n w).symm,(pathLast_ofFn n w).symm⟩
  simpa only [List.ofFn_get] using hp q.length q.get (fun h => hq (List.length_eq_zero_iff.mp h))

theorem packedAE_each_fibre {Q : Measure (PackedPath X Y)} {P : PackedPath X Y → Prop}
    (h : ∀ᵐ p ∂Q, P p) (k : ℕ) :
    ∀ᵐ w ∂Q.comap (Sigma.mk k), P (Sigma.mk k w) := by
  apply (measurableEmbedding_sigma_mk_local k).ae_map_iff.mp
  rw [(measurableEmbedding_sigma_mk_local k).map_comap]
  exact ae_mono Measure.restrict_le_self h

theorem packedPathBank_start (Q : Measure (PackedPath X Y)) (x₀ : X)
    (h₀ : Q.comap (Sigma.mk 0) = 0) :
    pathStartLaw (packedPathBank Q) = Q.map (packedStart x₀) := by
  conv_rhs => rw [← sigma_measure_components Q,Measure.map_sum (measurable_packedStart x₀).aemeasurable]
  ext s hs
  rw [pathStartLaw,Measure.sum_apply _ hs,Measure.sum_apply _ hs]
  conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  have hz : ((Q.comap (Sigma.mk 0)).map (Sigma.mk 0) |>.map (packedStart x₀)) s = 0 := by
    simp [h₀]
  rw [hz,zero_add]
  apply tsum_congr
  intro n
  unfold packedPathBank
  rw [Measure.map_map (measurable_packedStart x₀) (measurable_sigma_mk_local (n+1)),
    Measure.map_map (g := fun w : (Fin (n+1) → X) × (Fin (n+1) → Y) => w.1 0)
      ((measurable_pi_apply 0).comp measurable_fst) (measurable_splitPackedWord _)]
  rfl

theorem packedPathBank_end (Q : Measure (PackedPath X Y)) (y₀ : Y)
    (h₀ : Q.comap (Sigma.mk 0) = 0) :
    pathEndLaw (packedPathBank Q) = Q.map (packedEnd y₀) := by
  conv_rhs => rw [← sigma_measure_components Q,Measure.map_sum (measurable_packedEnd y₀).aemeasurable]
  ext s hs
  rw [pathEndLaw,Measure.sum_apply _ hs,Measure.sum_apply _ hs]
  conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  have hz : ((Q.comap (Sigma.mk 0)).map (Sigma.mk 0) |>.map (packedEnd y₀)) s = 0 := by
    simp [h₀]
  rw [hz,zero_add]
  apply tsum_congr
  intro n
  unfold packedPathBank
  rw [Measure.map_map (measurable_packedEnd y₀) (measurable_sigma_mk_local (n+1)),
    Measure.map_map (g := fun w : (Fin (n+1) → X) × (Fin (n+1) → Y) => w.2 (Fin.last n))
      ((measurable_pi_apply (Fin.last n)).comp measurable_snd) (measurable_splitPackedWord _)]
  rfl

theorem measurable_packedGood (S : Set (X × Y)) (hS : MeasurableSet S) (d : ℝ≥0∞) :
    MeasurableSet {p : PackedPath X Y | p.1 ≠ 0 ∧ ((p.1-1 : ℕ) : ℝ≥0∞) ≤ d ∧ ∀ i, p.2 i ∈ S} := by
  apply measurableSet_sigma_iff.mpr
  intro k
  change MeasurableSet {w : Fin k → X × Y | k ≠ 0 ∧ ((k-1 : ℕ) : ℝ≥0∞) ≤ d ∧ ∀ i, w i ∈ S}
  by_cases hk : k ≠ 0 ∧ ((k-1 : ℕ) : ℝ≥0∞) ≤ d
  · have he : {w : Fin k → X × Y | k ≠ 0 ∧ ((k-1 : ℕ) : ℝ≥0∞) ≤ d ∧ ∀ i, w i ∈ S} =
        ⋂ i : Fin k, (fun w : Fin k → X × Y => w i) ⁻¹' S := by
      ext w
      constructor
      · intro hw
        exact mem_iInter.mpr hw.2.2
      · intro hw
        exact ⟨hk.1,hk.2,mem_iInter.mp hw⟩
    rw [he]
    exact MeasurableSet.iInter (fun i : Fin k => (measurable_pi_apply i) hS)
  · have he : {w : Fin k → X × Y | k ≠ 0 ∧ ((k-1 : ℕ) : ℝ≥0∞) ≤ d ∧ ∀ i, w i ∈ S} = ∅ := by
      ext w
      simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      exact fun h => hk ⟨h.1,h.2.1⟩
    rw [he]
    exact MeasurableSet.empty

theorem packedGood_budget {Q : Measure (PackedPath X Y)} {S : Set (X × Y)} {d : ℝ≥0∞}
    (hS : MeasurableSet S)
    (hQ : ∀ᵐ p ∂Q, p.1 ≠ 0 ∧ ((p.1-1 : ℕ) : ℝ≥0∞) ≤ d ∧ ∀ i, p.2 i ∈ S) :
    Q.comap (Sigma.mk 0) = 0 ∧ (∀ n : ℕ, (n : ℝ≥0∞) > d → packedPathBank Q n = 0) ∧
      ∀ᵐ z ∂pathForwardLaw (packedPathBank Q), z ∈ S := by
  have hz (k : ℕ) (hk : k = 0 ∨ ((k-1 : ℕ) : ℝ≥0∞) > d) : Q.comap (Sigma.mk k) = 0 := by
    have h := packedAE_each_fibre hQ k
    have he : ∀ᵐ (_ : Fin k → X × Y) ∂Q.comap (Sigma.mk k), False :=
      h.mono (fun _ w => hk.elim w.1 (fun hh => (not_le_of_gt hh) w.2.1))
    simpa only [ae_iff,not_false_eq_true,Set.ofPred_true,Measure.measure_univ_eq_zero] using he
  refine ⟨hz 0 (Or.inl rfl),fun n hn => ?_,?_⟩
  · unfold packedPathBank
    have h := hz (n+1) (Or.inr (by simpa using hn))
    rw [h,Measure.map_zero]
  · rw [pathForwardLaw,Measure.ae_sum_iff]
    intro n
    rw [← Measure.sum_fintype,Measure.ae_sum_iff]
    intro i
    have he : ∀ᵐ w ∂Q.comap (Sigma.mk (n+1)), w i ∈ S :=
      (packedAE_each_fibre hQ (n+1)).mono (fun _ h => h.2.2 i)
    unfold packedPathBank
    rw [Measure.map_map (measurable_pathFwd n i) (measurable_splitPackedWord _)]
    exact (ae_map_iff ((measurable_pathFwd n i).comp (measurable_splitPackedWord _)).aemeasurable hS).mpr he

#print axioms packedGood_budget
#print axioms packedPathBank_start
#print axioms packedPathBank_end

def rawWord (n : ℕ) (w : (Fin (n+1) → X) × (Fin (n+1) → Y)) : List (X × Y) :=
  List.ofFn (fun i => (w.1 i,w.2 i))

private theorem integral_rawBackward (n : ℕ) (P : Measure ((Fin (n+1) → X) × (Fin (n+1) → Y)))
    (s : Set (X × Y)) (hs : MeasurableSet s) :
    (∑ i, P.map (pathBwd n i)) s =
      ∫⁻ w, ((pathBackward (rawWord n w)).map (s.indicator (1 : X × Y → ℝ≥0∞))).sum ∂P := by
  have he (w : (Fin (n+1) → X) × (Fin (n+1) → Y)) :
      ((pathBackward (rawWord n w)).map (s.indicator (1 : X × Y → ℝ≥0∞))).sum =
        ∑ i : Fin n, ((s.indicator (1 : X × Y → ℝ≥0∞)) (pathBwd n i w)) := by
    unfold rawWord
    rw [pathBackward_ofFn,List.map_ofFn,List.sum_ofFn]
    rfl
  simp_rw [Measure.finsetSum_apply,he]
  have hm (i : Fin n) : Measurable (fun w : (Fin (n+1) → X) × (Fin (n+1) → Y) =>
      (s.indicator (1 : X × Y → ℝ≥0∞)) (pathBwd n i w)) :=
    (measurable_const.indicator hs).comp (measurable_pathBwd n i)
  rw [lintegral_finsetSum Finset.univ (fun i _ => hm i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.map_apply (measurable_pathBwd n i) hs]
  exact (lintegral_indicator_one ((measurable_pathBwd n i) hs)).symm

/-- Borel length-variable compression of actual physical paths, with
exact endpoint laws and no creation of any backward occurrence. -/
theorem compressPhysicalPathBank (B : PhysicalPathBank X Y) (S : Set (X × Y))
    (hS : MeasurableSet S) (d : ℝ≥0∞) (x₀ : X) (y₀ : Y)
    (F : (n : ℕ) → ((Fin (n+1) → X) × (Fin (n+1) → Y)) → PackedPath X Y)
    (hF : ∀ n, Measurable (F n))
    (hCore : ∀ n, ∀ᵐ w ∂B n, ∃ q : List (X × Y), q ≠ [] ∧
      (∀ e ∈ q, e ∈ S) ∧ ((q.length-1 : ℕ) : ℝ≥0∞) ≤ d ∧
      pathFirst q = pathFirst (rawWord n w) ∧ pathLast q = pathLast (rawWord n w) ∧
      (pathBackward q).Sublist (pathBackward (rawWord n w)) ∧ F n w = ⟨q.length,q.get⟩) :
    ∃ C : PhysicalPathBank X Y,
      C = packedPathBank (Measure.sum fun n => (B n).map (F n)) ∧
      pathStartLaw C = pathStartLaw B ∧ pathEndLaw C = pathEndLaw B ∧
      pathBackwardLaw C ≤ pathBackwardLaw B ∧
      (∀ n : ℕ, (n : ℝ≥0∞) > d → C n = 0) ∧
      ∀ᵐ z ∂pathForwardLaw C, z ∈ S := by
  let Q : Measure (PackedPath X Y) := Measure.sum fun n => (B n).map (F n)
  have hQ : ∀ᵐ p ∂Q, p.1 ≠ 0 ∧ ((p.1-1 : ℕ) : ℝ≥0∞) ≤ d ∧ ∀ i, p.2 i ∈ S := by
    apply Measure.ae_sum_iff.mpr
    intro n
    apply (ae_map_iff (hF n).aemeasurable (measurable_packedGood S hS d)).mpr
    filter_upwards [hCore n] with w h
    obtain ⟨q,hq,hqS,hqD,_,_,_,he⟩ := h
    rw [he]
    exact ⟨fun hh => hq (List.length_eq_zero_iff.mp hh),hqD,fun i => hqS _ (List.get_mem q i)⟩
  obtain ⟨h₀,hCap,hSupp⟩ := packedGood_budget hS hQ
  refine ⟨packedPathBank Q,rfl,?_,?_,?_,hCap,hSupp⟩
  · rw [packedPathBank_start Q x₀ h₀]
    change (Measure.sum (fun n => (B n).map (F n))).map (packedStart x₀) = _
    rw [Measure.map_sum (measurable_packedStart x₀).aemeasurable,pathStartLaw]
    congr 1
    funext n
    rw [Measure.map_map (measurable_packedStart x₀) (hF n)]
    apply Measure.map_congr
    filter_upwards [hCore n] with w h
    obtain ⟨q,hq,_,_,hf,_,_,he⟩ := h
    change packedStart x₀ (F n w) = w.1 0
    rw [he]
    exact Option.some.inj ((packedEndpoints_of_ne_nil q hq x₀ y₀).1.trans
      (hf.trans (pathFirst_ofFn _ _)))
  · rw [packedPathBank_end Q y₀ h₀]
    change (Measure.sum (fun n => (B n).map (F n))).map (packedEnd y₀) = _
    rw [Measure.map_sum (measurable_packedEnd y₀).aemeasurable,pathEndLaw]
    congr 1
    funext n
    rw [Measure.map_map (measurable_packedEnd y₀) (hF n)]
    apply Measure.map_congr
    filter_upwards [hCore n] with w h
    obtain ⟨q,hq,_,_,_,hl,_,he⟩ := h
    change packedEnd y₀ (F n w) = w.2 (Fin.last n)
    rw [he]
    exact Option.some.inj ((packedEndpoints_of_ne_nil q hq x₀ y₀).2.trans
      (hl.trans (pathLast_ofFn _ _)))
  · apply Measure.le_iff.mpr
    intro s hs
    rw [packedPathBank_backward_eval Q s hs,pathBackwardLaw,Measure.sum_apply _ hs]
    change (∫⁻ z, packedBackwardScore s z ∂Measure.sum (fun n => (B n).map (F n))) ≤ _
    rw [lintegral_sum_measure]
    apply ENNReal.tsum_le_tsum
    intro n
    rw [lintegral_map (measurable_packedBackwardScore s hs) (hF n),integral_rawBackward n _ s hs]
    apply lintegral_mono_ae
    filter_upwards [hCore n] with w h
    obtain ⟨q,_,_,_,_,_,hb,he⟩ := h
    rw [he]
    simpa only [packedBackwardScore,List.ofFn_get] using pathBackward_indicator_sublist hb s

#print axioms compressPhysicalPathBank

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem isShortcutFree_iff_pairwise (R : X → Y → Prop) (q : List (X × Y)) :
    IsShortcutFree R q ↔ q.Pairwise (fun a b => ¬ R a.1 b.2) := by
  constructor
  · intro h
    induction q with
    | nil => exact List.Pairwise.nil
    | cons a q ih =>
      apply List.pairwise_cons.mpr
      refine ⟨fun b hb => ?_,ih ?_⟩
      · obtain ⟨m,r,he⟩ := List.append_of_mem hb
        exact h [] a m b r (by simp only [he,List.nil_append])
      · intro l u m v r he
        exact h (a::l) u m v r (by simp only [he,List.cons_append])
  · intro h l u m v r he
    rw [he] at h
    exact (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1 v
      (List.mem_append.mpr (Or.inr List.mem_cons_self))

def packedNoShortcut (S : Set (X × Y)) (p : PackedPath X Y) : Prop :=
  ∀ i j : Fin p.1, i < j → ((p.2 i).1,(p.2 j).2) ∉ S

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem packedNoShortcut_iff (S : Set (X × Y)) (p : PackedPath X Y) :
    packedNoShortcut S p ↔ IsShortcutFree (fun x y => (x,y) ∈ S) (List.ofFn p.2) := by
  rw [isShortcutFree_iff_pairwise,List.pairwise_ofFn]
  rfl

/-- All complete-measurable readouts of a Borel map can be pushed
forward a.e. without completing the actual output measure. -/
private theorem ae_map_of_nullMeasurable_local {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {f : A → B} (hf : Measurable f) {P : B → Prop}
    (hP : NullMeasurableSet {z | P z} (μ.map f)) (h : ∀ᵐ w ∂μ, P (f w)) :
    ∀ᵐ z ∂μ.map f, P z := by
  rw [ae_iff,← Set.compl_ofPred,Measure.map_apply₀ hf.aemeasurable hP.compl]
  exact ae_iff.mp h

section ClosedTest

variable [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [OpensMeasurableSpace (X × Y)]

theorem packedNoShortcut_nullMeasurable (Q : Measure (PackedPath X Y)) [IsFiniteMeasure Q]
    {S : Set (X × Y)} (hS : AnalyticSet S) : NullMeasurableSet {z | packedNoShortcut S z} Q := by
  have hCar (k : ℕ) : ∃ B : Set (X × Y), MeasurableSet B ∧
      ∀ᵐ w ∂Q.comap (Sigma.mk k), ∀ i j : Fin k, ((w i).1,(w j).2) ∈ S ↔ ((w i).1,(w j).2) ∈ B := by
    let pair (ij : Fin k × Fin k) (w : Fin k → X × Y) : X × Y :=
      ((w ij.1).1,(w ij.2).2)
    have hPair (ij : Fin k × Fin k) : Measurable (pair ij) :=
      (measurable_fst.comp (measurable_pi_apply ij.1)).prodMk
        (measurable_snd.comp (measurable_pi_apply ij.2))
    let ν (ij : Fin k × Fin k) := (Q.comap (Sigma.mk k)).map (pair ij)
    have hFin (ij : Fin k × Fin k) : IsFiniteMeasure (ν ij) := by
      have hm : Q.comap (Sigma.mk k) univ ≤ Q univ := by
        let e := measurableEmbedding_sigma_mk_local (W := fun j : ℕ => Fin j → X × Y) k
        rw [Measure.comap_apply _ e.injective e.measurableSet_image' Q MeasurableSet.univ]
        exact measure_mono (subset_univ _)
      let _ : IsFiniteMeasure (Q.comap (Sigma.mk k)) := ⟨hm.trans_lt (measure_lt_top Q _)⟩
      unfold ν
      infer_instance
    obtain ⟨A,hA,hSubset,hNull⟩ := analytic_common_borel_core ν hS
    refine ⟨A,hA,ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ?_))⟩
    have hAvoid : ∀ᵐ p ∂ν (i,j), p ∉ S \ A := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_mem_eq] using hNull (i,j)
    have he := ae_of_ae_map (hPair (i,j)).aemeasurable hAvoid
    filter_upwards [he] with w hw
    exact ⟨fun hs => Classical.byContradiction (fun ha => hw ⟨hs,ha⟩),fun ha => hSubset ha⟩
  choose B hB hBE using hCar
  let good : Set (PackedPath X Y) := {z | packedNoShortcut (B z.1) z}
  have hGood : MeasurableSet good := by
    apply measurableSet_sigma_iff.mpr
    intro k
    have he : Sigma.mk k ⁻¹' good =
        ⋂ i : Fin k, ⋂ j : {j : Fin k // i < j},
          (fun w : Fin k → X × Y => ((w i).1,(w j.1).2)) ⁻¹' (B k)ᶜ := by
      ext w
      change (∀ i j : Fin k, i < j → ((w i).1,(w j).2) ∉ B k) ↔ _
      simp only [Set.mem_iInter,Set.mem_preimage,Set.mem_compl_iff,Subtype.forall]
    rw [he]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      ((measurable_fst.comp (measurable_pi_apply i)).prodMk
        (measurable_snd.comp (measurable_pi_apply j.1))) (hB k).compl
  apply hGood.nullMeasurableSet.congr
  change ∀ᵐ z ∂Q, (z ∈ good) = (z ∈ {z | packedNoShortcut S z})
  rw [← sigma_measure_components Q,Measure.ae_sum_iff]
  intro k
  apply (measurableEmbedding_sigma_mk_local k).ae_map_iff.mpr
  filter_upwards [hBE k] with w hw
  change (∀ i j : Fin k, i < j → ((w i).1,(w j).2) ∉ B k) =
    (∀ i j : Fin k, i < j → ((w i).1,(w j).2) ∉ S)
  exact propext ⟨fun h i j hij hs => h i j hij ((hw i j).mp hs),
    fun h i j hij hs => h i j hij ((hw i j).mpr hs)⟩

end ClosedTest

#print axioms isShortcutFree_iff_pairwise
#print axioms packedNoShortcut_nullMeasurable

section AnalyticPack

variable [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [OpensMeasurableSpace (X × Y)]

theorem analytic_compressPhysicalPathBank (B : PhysicalPathBank X Y)
    (hFin : ∀ n, IsFiniteMeasure (B n)) (S : Set (X × Y)) (hS : AnalyticSet S)
    (d : ℝ≥0∞) (x₀ : X) (y₀ : Y)
    (hDepth : ∀ q : List (X × Y), IsAlternating (fun x y => (x,y) ∈ S) q →
      IsShortcutFree (fun x y => (x,y) ∈ S) q → ((q.length-1 : ℕ) : ℝ≥0∞) ≤ d)
    (hInput : ∀ n, ∀ᵐ w ∂B n, (∀ i : Fin (n+1), (w.1 i,w.2 i) ∈ S) ∧
      (∀ i : Fin n, (w.1 i.succ,w.2 i.castSucc) ∈ S)) :
    ∃ C : PhysicalPathBank X Y,
      pathStartLaw C = pathStartLaw B ∧ pathEndLaw C = pathEndLaw B ∧
      pathBackwardLaw C ≤ pathBackwardLaw B ∧
      (∀ n : ℕ, (n : ℝ≥0∞) > d → C n = 0) ∧
      (∀ n, ∀ᵐ w ∂C n, IsShortcutFree (fun x y => (x,y) ∈ S) (rawWord n w)) ∧
      ∀ᵐ z ∂pathForwardLaw C, z ∈ S := by
  let I := Σ n : ℕ, Fin (n+1) × Fin (n+1)
  let pair (i : I) (w : PairInput i.1 X Y) : X × Y :=
    (w.1 i.2.1,w.2 i.2.2)
  have hPair (i : I) : Measurable (pair i) :=
    ((measurable_pi_apply i.2.1).comp measurable_fst).prodMk
      ((measurable_pi_apply i.2.2).comp measurable_snd)
  let Q (i : I) : Measure (X × Y) := (B i.1).map (pair i)
  have hQ (i : I) : IsFiniteMeasure (Q i) := by
    let _ := hFin i.1
    change IsFiniteMeasure ((B i.1).map (pair i))
    infer_instance
  obtain ⟨S₀,hS₀,hSub,hZero⟩ := analytic_common_borel_core Q hS
  have hAgree (n : ℕ) : ∀ᵐ w ∂B n, ∀ ij : Fin (n+1) × Fin (n+1),
      (w.1 ij.1,w.2 ij.2) ∈ S ↔ (w.1 ij.1,w.2 ij.2) ∈ S₀ := by
    apply ae_all_iff.mpr
    intro ij
    have hAvoid : ∀ᵐ p ∂Q ⟨n,ij⟩, p ∉ S \ S₀ := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_mem_eq] using hZero ⟨n,ij⟩
    have he := ae_of_ae_map (hPair ⟨n,ij⟩).aemeasurable hAvoid
    filter_upwards [he] with w hz
    change (w.1 ij.1,w.2 ij.2) ∉ S \ S₀ at hz
    exact ⟨fun hs => Classical.byContradiction (fun hb => hz ⟨hs,hb⟩),fun hs => hSub hs⟩
  have hS' : MeasurableSet {z : X × Y | (z.1,z.2) ∈ S₀} := by simpa using hS₀
  let obs (k : ℕ) (w : Fin k → X × Y) : PackedPath X Y := ⟨k,w⟩
  have hObs (k : ℕ) : Measurable (obs k) :=
    measurable_sigma_mk_local (W := fun j : ℕ => Fin j → X × Y) k
  choose F hFm hFgood using fun n =>
    measurable_path_compress_observable_provenance n (fun x y => (x,y) ∈ S₀)
      hS' obs hObs
  have hCore (n : ℕ) : ∀ᵐ w ∂B n, ∃ q : List (X × Y), q ≠ [] ∧
      (∀ e ∈ q, e ∈ S₀) ∧ ((q.length-1 : ℕ) : ℝ≥0∞) ≤ d ∧
      pathFirst q = pathFirst (rawWord n w) ∧ pathLast q = pathLast (rawWord n w) ∧
      (pathBackward q).Sublist (pathBackward (rawWord n w)) ∧ F n w = ⟨q.length,q.get⟩ ∧
      IsShortcutFree (fun x y => (x,y) ∈ S) q := by
    filter_upwards [hAgree n,hInput n] with w hEquiv hIn
    have hRel : (fun i j => (w.1 i,w.2 j) ∈ S) = (fun i j => (w.1 i,w.2 j) ∈ S₀) :=
      funext (fun i => funext (fun j => propext (hEquiv (i,j))))
    have hp : IsAlternating (fun x y => (x,y) ∈ S₀) (rawWord n w) := by
      refine ⟨mt List.ofFn_eq_nil_iff.1 (Nat.succ_ne_zero _),?_,?_⟩
      · intro e he
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
        exact (hEquiv (i,i)).mp (hIn.1 i)
      · rw [rawWord,pathBackward_ofFn]
        intro e he
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
        exact (hEquiv (i.succ,i.castSucc)).mp (hIn.2 i)
    obtain ⟨q,ids,hid,hqB,hsB,hFirst,hLast,hBackward,_,hObsEq⟩ := hFgood n w hp
    have hqS : IsAlternating (fun x y => (x,y) ∈ S) q :=
      ⟨hqB.1,fun e he => hSub (hqB.2.1 e he),fun e he => hSub (hqB.2.2 e he)⟩
    have hShort : IsShortcutFree (fun x y => (x,y) ∈ S) q := by
      have hi : IsShortcutFree (fun i j => (w.1 i,w.2 j) ∈ S₀) ids :=
        shortcutFree_pairMap_pull _ w.1 w.2 ids (hid ▸ hsB)
      rw [hid]
      exact shortcutFree_pairMap _ w.1 w.2 ids (hRel.symm ▸ hi)
    exact ⟨q,hqB.1,hqB.2.1,hDepth q hqS hShort,hFirst,hLast,hBackward,hObsEq,hShort⟩
  have hCore' (n : ℕ) : ∀ᵐ w ∂B n, ∃ q : List (X × Y), q ≠ [] ∧
      (∀ e ∈ q, e ∈ S₀) ∧ ((q.length-1 : ℕ) : ℝ≥0∞) ≤ d ∧
      pathFirst q = pathFirst (rawWord n w) ∧ pathLast q = pathLast (rawWord n w) ∧
      (pathBackward q).Sublist (pathBackward (rawWord n w)) ∧ F n w = ⟨q.length,q.get⟩ :=
    (hCore n).mono fun _ ⟨q,h0,h1,h2,h3,h4,h5,h6,_⟩ => ⟨q,h0,h1,h2,h3,h4,h5,h6⟩
  obtain ⟨C,rfl,hFst,hLst,hBack,hCap,hC⟩ := compressPhysicalPathBank B S₀ hS₀ d x₀ y₀ F hFm hCore'
  let P : Measure (PackedPath X Y) := Measure.sum (fun n => (B n).map (F n))
  have hP : ∀ᵐ z ∂P, packedNoShortcut S z := by
    apply Measure.ae_sum_iff.mpr
    intro n
    let _ := hFin n
    apply ae_map_of_nullMeasurable_local (hFm n) (packedNoShortcut_nullMeasurable _ hS)
    filter_upwards [hCore n] with w hw
    obtain ⟨q,_,_,_,_,_,_,he,hq⟩ := hw
    rw [he,packedNoShortcut_iff]
    simpa only [List.ofFn_get] using hq
  refine ⟨packedPathBank P,hFst,hLst,hBack,hCap,?_,hC.mono (fun _ h => hSub h)⟩
  intro n
  have he : MeasurableEmbedding (splitPackedWord (X:=X) (Y:=Y) (n+1)) := by
    let e : (Fin (n+1) → X × Y) ≃ᵐ ((Fin (n+1) → X) × (Fin (n+1) → Y)) :=
      { toFun := splitPackedWord (n+1)
        invFun := fun w i => (w.1 i,w.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        measurable_toFun := measurable_splitPackedWord _
        measurable_invFun := Measurable.of_eval fun i => measurable_pathFwd n i }
    exact e.measurableEmbedding
  apply he.ae_map_iff.mpr
  filter_upwards [packedAE_each_fibre hP (n+1)] with w hw
  exact (packedNoShortcut_iff S ⟨n+1,w⟩).mp hw

end AnalyticPack

#print axioms analytic_compressPhysicalPathBank



theorem pathBank_tail_mass (B : PhysicalPathBank X Y) (k : ℕ) :
    (∑' n : ℕ, if k < n then B n univ else 0) ≤ (pathBackwardLaw B) univ / (k+1 : ℕ) := by
  have hk₀ : ((k+1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have hkT : ((k+1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  apply (ENNReal.le_div_iff_mul_le (Or.inl hk₀) (Or.inl hkT)).mpr
  rw [← ENNReal.tsum_mul_right,pathBank_backward_mass]
  apply ENNReal.tsum_le_tsum
  intro n
  by_cases hn : k < n
  · rw [ite_eq_left hn,mul_comm]
    have hkn : ((k+1 : ℕ) : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast Nat.succ_le_of_lt hn
    gcongr
  · simp [hn]

theorem pathBank_isFinite_of_start (B : PhysicalPathBank X Y)
    (h : IsFiniteMeasure (pathStartLaw B)) (n : ℕ) : IsFiniteMeasure (B n) := by
  have hb : (B n).map (fun w => w.1 0) ≤ pathStartLaw B :=
    Measure.le_sum (fun j => (B j).map (fun w => w.1 0)) n
  have hmass : B n univ ≤ pathStartLaw B univ := by
    have e := hb univ
    rw [Measure.map_apply (f := fun w : (Fin (n+1) → X) × (Fin (n+1) → Y) => w.1 0)
      ((measurable_pi_apply 0).comp measurable_fst) MeasurableSet.univ,preimage_univ] at e
    exact e
  exact ⟨hmass.trans_lt (measure_lt_top _ _)⟩

noncomputable def physicalRepairDepth (S : Set (X × Y)) : ℝ≥0∞ :=
  ⨆ q : List (X × Y), if IsAlternating (fun x y => (x,y) ∈ S) q ∧
      IsShortcutFree (fun x y => (x,y) ∈ S) q then ((q.length-1 : ℕ) : ℝ≥0∞) else 0

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem physicalRepairDepth_le_iff (S : Set (X × Y)) (d : ℝ≥0∞) :
    physicalRepairDepth S ≤ d ↔ ∀ q : List (X × Y), IsAlternating (fun x y => (x,y) ∈ S) q →
      IsShortcutFree (fun x y => (x,y) ∈ S) q → ((q.length-1 : ℕ) : ℝ≥0∞) ≤ d := by
  unfold physicalRepairDepth
  rw [iSup_le_iff]
  constructor
  · intro h q ha hs
    simpa only [ite_eq_left (And.intro ha hs)] using h q
  · intro h q
    split_ifs with he
    · exact h q he.1 he.2
    · exact zero_le

#print axioms pathBank_tail_mass
#print axioms physicalRepairDepth_le_iff

section PhysicalSharpRepair

variable [StandardBorelSpace X] [StandardBorelSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [OpensMeasurableSpace (X × Y)]

/-- Fixed-input physical analytic path accounting and positive repair,
on the original two standard Borel spaces. All edge occurrence laws
are measures, including multiplicities. No parametric assertion for a
moving analytic relation is made. -/
theorem physical_sharp_repair_account (S : Set (X × Y)) (hS : AnalyticSet S)
    (x₀ : X) (y₀ : Y) (σ π : Measure (X × Y)) [IsFiniteMeasure σ] [IsFiniteMeasure π]
    (a : Measure X) (b : Measure Y) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (hσX : σ.fst ≤ a) (hσY : σ.snd ≤ b) (hπX : π.fst ≤ a) (hπY : π.snd ≤ b)
    (hs : ∀ᵐ z ∂σ, z ∈ S) (hp : ∀ᵐ z ∂π, z ∈ S) :
    let d := physicalRepairDepth S
    let δ := σ univ - π univ
    ∃ C : PhysicalPathBank X Y,
      pathStartLaw C univ = δ ∧ pathStartLaw C ≤ a - π.fst ∧
      pathEndLaw C ≤ b - π.snd ∧ pathBackwardLaw C ≤ π ∧
      (∀ n : ℕ, d < (n : ℝ≥0∞) → C n = 0) ∧
      (∀ n, ∀ᵐ w ∂C n, IsAlternating (fun x y => (x,y) ∈ S) (rawWord n w) ∧
        IsShortcutFree (fun x y => (x,y) ∈ S) (rawWord n w)) ∧
      (∀ k : ℕ, (∑' n : ℕ, if k < n then C n univ else 0) ≤ π univ / (k+1 : ℕ)) ∧
      let ρ := flipPhysicalPaths π C
      ∃ fin : IsFiniteMeasure ρ, letI := fin
        ρ.fst ≤ a ∧ ρ.snd ≤ b ∧ (∀ᵐ z ∂ρ, z ∈ S) ∧
        ρ univ = π univ + δ ∧
        (ρ.toSignedMeasure - π.toSignedMeasure).totalVariation univ ≤ δ + 2 * min (d*δ) (π univ) := by
  intro d δ
  let _ : Nonempty X := ⟨x₀⟩
  let _ : Nonempty Y := ⟨y₀⟩
  obtain ⟨B,hMass,hA,hB,hBack,hPath⟩ := directed_raw_path_account_analytic
    S hS x₀ y₀ σ π a b hσX hσY hπX hπY hs hp
  have hFB (n : ℕ) : IsFiniteMeasure (B n) :=
    pathBank_isFinite_of_start B (isFiniteMeasure_of_le _ hA) n
  have hDep := (physicalRepairDepth_le_iff S d).mp (le_refl _)
  obtain ⟨C,hF,hL,hBack',hCap,hShort,hC⟩ := analytic_compressPhysicalPathBank B hFB
    S hS d x₀ y₀ hDep hPath
  have hBackward : pathBackwardLaw C ≤ π := hBack'.trans hBack
  have hForward' (n : ℕ) (i : Fin (n+1)) : ∀ᵐ w ∂C n, pathFwd n i w ∈ S := by
    have hn := Measure.ae_sum_iff.mp hC n
    rw [← Measure.sum_fintype] at hn
    exact ae_of_ae_map (measurable_pathFwd n i).aemeasurable (Measure.ae_sum_iff.mp hn i)
  have hBackward' (n : ℕ) (i : Fin n) : ∀ᵐ w ∂C n, pathBwd n i w ∈ S := by
    have hc : ∀ᵐ z ∂pathBackwardLaw C, z ∈ S := ae_mono hBackward hp
    have hn := Measure.ae_sum_iff.mp hc n
    rw [← Measure.sum_fintype] at hn
    exact ae_of_ae_map (measurable_pathBwd n i).aemeasurable (Measure.ae_sum_iff.mp hn i)
  have hBoth (n : ℕ) : ∀ᵐ w ∂C n,
      IsAlternating (fun x y => (x,y) ∈ S) (rawWord n w) ∧
      IsShortcutFree (fun x y => (x,y) ∈ S) (rawWord n w) := by
    filter_upwards [ae_all_iff.mpr (hForward' n),ae_all_iff.mpr (hBackward' n),hShort n] with w hf hb hh
    refine ⟨⟨mt List.ofFn_eq_nil_iff.1 (Nat.succ_ne_zero _),?_,?_⟩,hh⟩
    · intro e he
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
      exact hf i
    · rw [rawWord,pathBackward_ofFn]
      intro e he
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
      exact hb i
  refine ⟨C,?_,hF.symm ▸ hA,hL.symm ▸ hB,hBackward,hCap,hBoth,?_,?_⟩
  · rw [hF,hMass]
  · intro k
    apply (pathBank_tail_mass C k).trans
    have ht := hBackward univ
    gcongr
  · have hh := flipPhysicalPaths_certificate π C a b hBackward (hF.symm ▸ hA)
      (hL.symm ▸ hB) hπX hπY (fun x y => (x,y) ∈ S) hp hC d hCap
    rwa [hF,hMass] at hh

end PhysicalSharpRepair

#print axioms physical_sharp_repair_account

end InvariantsUniversality.Transport.SharpRepair
