import IU231ProductMaps
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Piecewise

/-! Least-Supports.tex lines 34–57, 596–599. For a Borel rectangle
the first read is fixed. The other read varies continuously in measure
by the fixed marginal of each splice. This gives the open probability
test by increasing finite unions of basic rectangles. -/

open Set Function Filter MeasureTheory Topology TopologicalSpace
open InvariantsUniversality.PrimeExtension
open scoped Classical Topology ENNReal symmDiff

namespace InvariantsUniversality.Resampling
noncomputable section

variable {X : ℕ → Type*} {Y : Type*}

private theorem joint_splice_cont [∀ i, TopologicalSpace (X i)] :
    Continuous (fun p : Cantor × Pair X => splice (bitsSupport p.1) p.2.1 p.2.2) := by
  apply continuous_pi
  intro i
  have hc : IsClopen {p : Cantor × Pair X | i ∈ bitsSupport p.1} :=
    (isClopen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply i).comp continuous_fst)
  unfold splice
  apply Continuous.if
  · rw [hc.frontier_eq]
    exact fun _ h => h.elim
  · exact (continuous_apply i).comp continuous_snd.snd
  · exact (continuous_apply i).comp continuous_snd.fst

variable [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)]
    [MeasurableSpace Y] {f : Bank X → Y}

private theorem meas_read (mf : Measurable f) (a : Cantor) :
    Measurable (readPair f a) :=
  (mf.comp measurable_fst).prodMk (mf.comp (measurable_splice (bitsSupport a)))

/-- Continuity of indicator tests in L¹ of the original pair law. -/
private def stableTest (f : Bank X → Y) (U : Set (Y × Y)) : Prop :=
  MeasurableSet U ∧ ∀ a, Tendsto (fun b => (pairLaw μ).real
    ((readPair f b ⁻¹' U) ∆ (readPair f a ⁻¹' U))) (𝓝 a) (𝓝 0)

private theorem stable_union {U V : Set (Y × Y)}
    (h : stableTest μ f U) (k : stableTest μ f V) :
    stableTest μ f (U ∪ V) := by
  refine ⟨h.1.union k.1,fun a => ?_⟩
  have d := (h.2 a).add (k.2 a)
  rw [add_zero] at d
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds d
  · exact fun _ => measureReal_nonneg
  intro b
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  simp only [preimage_union,Set.symmDiff_def]
  grind

private theorem stable_continuous (mf : Measurable f)
    {U : Set (Y × Y)} (h : stableTest μ f U) :
    Continuous (fun a => (pairLaw μ).real (readPair f a ⁻¹' U)) := by
  have m (a) := ((meas_read mf a) h.1).nullMeasurableSet (μ := pairLaw μ)
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(h.2 a).eventually (gt_mem_nhds hε)] with b hb
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_measureReal_sub_le_measureReal_symmDiff (m b) (m a)) hb

variable [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)]

private theorem stable_rectangle (mf : Measurable f) {A B : Set Y}
    (mA : MeasurableSet A) (mB : MeasurableSet B) :
    stableTest μ f (A ×ˢ B) := by
  let T : Cantor → C(Pair X,Bank X) := fun a =>
    ⟨fun z => splice (bitsSupport a) z.1 z.2,continuous_splice (bitsSupport a)⟩
  have ct : Continuous T :=
    ContinuousMap.continuous_of_continuous_uncurry T joint_splice_cont
  have mp (a) : MeasurePreserving (T a) (pairLaw μ) (Measure.infinitePi μ) :=
    preserving_splice μ (bitsSupport a)
  refine ⟨mA.prod mB,fun a => ?_⟩
  have h := tendsto_measure_symmDiff_preimage_nhds_zero (ct.tendsto a)
    (.of_forall mp) (mp a) (mf mB).nullMeasurableSet (measure_ne_top _ _)
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
  · exact fun _ => measureReal_nonneg
  intro b
  have eq (s : Cantor) : readPair f s ⁻¹' (A ×ˢ B) =
      (Prod.fst ⁻¹' (f ⁻¹' A)) ∩ (T s ⁻¹' (f ⁻¹' B)) := rfl
  simp only [eq,← Set.inter_symmDiff_distrib_left]
  exact measureReal_mono inter_subset_right

variable [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y]

/-- The probability of an open test after a Borel observation has open
strict superlevel sets, with the original law on each factor. -/
theorem measure_open (mf : Measurable f) (U : Set (Y × Y)) (hU : IsOpen U) (q : ℝ) :
    IsOpen {a : Cantor | q < ((pairLaw μ).map (readPair f a)).real U} := by
  let B := countableBasis Y
  let D := {s ∈ Set.image2 (· ×ˢ ·) B B | s ⊆ U}
  have b := isBasis_countableBasis Y
  have cb : B.Countable := countable_countableBasis Y
  have cd : D.Countable :=
    (cb.image2 cb (· ×ˢ ·)).mono (fun _ h => h.1)
  let _ : Countable D := cd.to_subtype
  have reg (s : D) : stableTest μ f s.val := by
    obtain ⟨A,hA,V,hV,e⟩ := s.property.1
    rw [← e]
    exact stable_rectangle μ mf (b.isOpen hA).measurableSet (b.isOpen hV).measurableSet
  let W (r : Finset D) := ⋃ s ∈ r,s.val
  have hw (r : Finset D) : stableTest μ f (W r) := by
    induction r using Finset.induction_on with
    | empty => simp [W,stableTest]
    | insert s r _ ih =>
      have e : W (insert s r) = s.val ∪ W r := by
        ext p
        simp only [W,mem_iUnion,Finset.mem_insert,mem_union]
        constructor
        · rintro ⟨u,hu,hp⟩
          rcases hu with rfl | hu
          · exact .inl hp
          · exact .inr ⟨u,hu,hp⟩
        · rintro (hp | ⟨u,hu,hp⟩)
          · exact ⟨s,.inl rfl,hp⟩
          · exact ⟨u,.inr hu,hp⟩
      rw [e]
      exact stable_union μ (reg s) ih
  have wsub (r : Finset D) : W r ⊆ U :=
    iUnion₂_subset fun s _ => s.property.2
  have mono : Monotone W := by
    intro r t h p hp
    obtain ⟨s,hs,hp⟩ := mem_iUnion₂.mp hp
    exact mem_iUnion₂.mpr ⟨s,h hs,hp⟩
  have total : (⋃ r, W r) = U := by
    apply Subset.antisymm (iUnion_subset wsub)
    intro p hp
    have hull : U = ⋃₀ D := (b.prod b).open_eq_sUnion' hU
    rw [hull] at hp
    obtain ⟨s,hs,hp⟩ := hp
    let j : D := ⟨s,hs⟩
    exact mem_iUnion.mpr ⟨{j},mem_iUnion₂.mpr ⟨j,Finset.mem_singleton_self j,hp⟩⟩
  have e (a) : ((pairLaw μ).map (readPair f a)).real U =
      (pairLaw μ).real (readPair f a ⁻¹' U) :=
    congrArg ENNReal.toReal (Measure.map_apply (meas_read mf a) hU.measurableSet)
  simp_rw [e]
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  change q < (pairLaw μ).real (readPair f a ⁻¹' U) at ha
  let A (r : Finset D) := readPair f a ⁻¹' W r
  have mA : Monotone A := fun _ _ h => preimage_mono (mono h)
  have lim := tendsto_measure_iUnion_atTop (μ := pairLaw μ) mA
  have eq : (⋃ r,A r) = readPair f a ⁻¹' U := by
    simp only [A,← preimage_iUnion,total]
  rw [eq] at lim
  have lr := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim
  obtain ⟨r,hr⟩ := (lr.eventually (lt_mem_nhds ha)).exists
  filter_upwards [((stable_continuous μ mf (hw r)).tendsto a).eventually
    (lt_mem_nhds hr)] with s hs
  exact lt_of_lt_of_le hs (measureReal_mono (preimage_mono (wsub r)))

#print axioms measure_open

end
end InvariantsUniversality.Resampling
