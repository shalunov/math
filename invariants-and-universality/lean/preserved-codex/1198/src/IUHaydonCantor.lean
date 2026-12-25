import IUHaydonClosed
import IUHaydonSplit
import Mathlib.Probability.ProductMeasure

/-! The Cantor stage and the first successor of the Haydon construction,
Koszmider and Silber, Definition 16. -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace Haydon.Cantor

noncomputable section

abbrev Bits := ℕ → Bool

/-- The two-point probability with both singleton masses equal to one half. -/
def fair : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

instance fair_probability : IsProbabilityMeasure fair := by
  constructor
  simpa [fair, Measure.smul_apply, Measure.add_apply, div_eq_mul_inv] using ENNReal.add_halves 1

@[simp] theorem fair_singleton (b : Bool) : fair {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [fair, Measure.smul_apply, Measure.add_apply, Set.indicator]

/-- The independent fair product at ω. -/
def law : Measure Bits := Measure.infinitePi (fun _ : ℕ => fair)

instance probability : IsProbabilityMeasure law := by
  unfold law
  infer_instance

theorem regular : Measure.Regular law := by infer_instance

theorem innerRegular : Measure.InnerRegular law := by infer_instance

/-- Every finite marginal is the corresponding finite product. -/
theorem map_restrict (I : Finset ℕ) :
    law.map (fun x : Bits => I.restrict x) = Measure.pi (fun _ : I => fair) :=
  Measure.infinitePi_map_restrict (X := fun _ : ℕ => Bool) (I := I) (fun _ => fair)

theorem finite_event (I : Finset ℕ) (S : Set (I → Bool)) :
    law ((fun x : Bits => I.restrict x) ⁻¹' S) = Measure.pi (fun _ : I => fair) S := by
  rw [← Measure.map_apply (I.measurable_restrict (X := fun _ => Bool)) S.toFinite.measurableSet,
    map_restrict]

def cylinder (I : Finset ℕ) (w : I → Bool) : Set Bits :=
  (fun x : Bits => I.restrict x) ⁻¹' {w}

theorem cylinder_measurable (I : Finset ℕ) (w : I → Bool) : MeasurableSet (cylinder I w) :=
  I.measurable_restrict (X := fun _ => Bool) (measurableSet_singleton w)

theorem cylinder_mass (I : Finset ℕ) (w : I → Bool) :
    law (cylinder I w) = (2 : ℝ≥0∞)⁻¹ ^ I.card := by
  rw [cylinder, finite_event, Measure.pi_singleton]
  simp

/-- For an arbitrary collection of words on I, multiply one cylinder mass
by the number of allowed words. -/
theorem finite_event_mass (I : Finset ℕ) (S : Set (I → Bool)) :
    law ((fun x : Bits => I.restrict x) ⁻¹' S) =
      (S.toFinite.toFinset.card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ I.card := by
  have h := sum_measure_preimage_singleton (μ := law) (f := fun x : Bits => I.restrict x)
    S.toFinite.toFinset (fun w _ => cylinder_measurable I w)
  rw [S.toFinite.coe_toFinset] at h
  rw [← h]
  change ∑ w ∈ S.toFinite.toFinset, law (cylinder I w) = _
  simp only [cylinder_mass, Finset.sum_const, nsmul_eq_mul]

/-- A positive measurable set has a measurable subset of strictly smaller
positive measure. This formulation also applies above the Cantor stage. -/
def Atomless {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) : Prop :=
  ∀ s, MeasurableSet s → 0 < ν s → ∃ t ⊆ s, MeasurableSet t ∧ 0 < ν t ∧ ν t < ν s

theorem atomless_of_map {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (π : Y → Bits)
    (hπ : Measurable π) (hmap : ν.map π = law) : Atomless ν := by
  intro s hs hpos
  obtain ⟨n,hn⟩ := ENNReal.exists_inv_two_pow_lt hpos.ne'
  let I := Finset.range n
  let block (w : I → Bool) := s ∩ π ⁻¹' cylinder I w
  have cover : s ⊆ ⋃ w, block w := fun y hy =>
    mem_iUnion.mpr ⟨I.restrict (π y), hy, rfl⟩
  have hU : ν (⋃ w, block w) ≠ 0 := (hpos.trans_le (measure_mono cover)).ne'
  obtain ⟨w,hw⟩ := exists_measure_pos_of_not_measure_iUnion_null hU
  have hm := cylinder_measurable I w
  refine ⟨block w,inter_subset_left,hs.inter (hπ hm),hw,?_⟩
  calc
    ν (block w) ≤ ν (π ⁻¹' cylinder I w) := measure_mono inter_subset_right
    _ = law (cylinder I w) := by rw [← Measure.map_apply hπ hm, hmap]
    _ < ν s := by simpa [cylinder_mass, I] using hn

theorem atomless : Atomless law := atomless_of_map law id measurable_id Measure.map_id

theorem null_singletons {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ν : Measure Y} (ha : Atomless ν) : NullSingletonClass ν := by
  constructor
  intro y
  by_contra h
  obtain ⟨t,ht,_,hp,hlt⟩ := ha {y} (measurableSet_singleton y) (pos_iff_ne_zero.mpr h)
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hp.ne'
  have he : x = y := ht hx
  subst x
  exact hlt.not_ge (measure_mono (singleton_subset_iff.mpr hx))

instance singleton_null : NullSingletonClass law := null_singletons atomless

/-- Properties of the actual space and measure above the Cantor stage. -/
structure FirstStep (F : Set Bits) (φ : Bits → Bool) : Prop where
  closed : IsClosed F
  nowhereDense : IsNowhereDense F
  large : 3 / 4 ≤ law F
  branch : ContinuousOn φ Fᶜ
  compact : CompactSpace (Split.Space F φ)
  hausdorff : T2Space (Split.Space F φ)
  countableBase : SecondCountableTopology (Split.Space F φ)
  onto : Function.Surjective (Split.proj (F := F) (φ := φ))
  continuous : Continuous (Split.proj (F := F) (φ := φ))
  marginal : (Split.law law F φ).map Split.proj = law
  probability : IsProbabilityMeasure (Split.law law F φ)
  regular : Measure.Regular (Split.law law F φ)
  innerRegular : Measure.InnerRegular (Split.law law F φ)
  atomless : Atomless (Split.law law F φ)
  nullSingletons : NullSingletonClass (Split.law law F φ)
  event : ∀ E : Set (Split.Space F φ), MeasurableSet E →
    Split.law law F φ E = law (Split.proj '' (E \ Split.proj ⁻¹' F)) +
      law (Split.proj '' (E ∩ (Split.proj ⁻¹' F ∩ Split.face F φ false))) / 2 +
      law (Split.proj '' (E ∩ (Split.proj ⁻¹' F ∩ Split.face F φ true))) / 2

theorem firstStep {F : Set Bits} (hF : IsClosed F) (hd : IsNowhereDense F)
    (hm : 3 / 4 ≤ law F) {φ : Bits → Bool} (hφ : ContinuousOn φ Fᶜ) :
    FirstStep F φ := by
  have hmap := Split.map_proj law hF hφ
  have ha := atomless_of_map _ _ Split.measurable_proj hmap
  exact ⟨hF,hd,hm,hφ,Split.compactSpace hF hφ,inferInstance,inferInstance,
    Split.surjective_proj,Split.continuous_proj,hmap,Split.probability law hF hφ,
    Split.regular law hF hφ,Split.innerRegular law hF hφ,ha,null_singletons ha,
    fun _ hE => Split.law_event law hF hφ hE⟩

/-- One closed set handles the whole countable family. The branch may be
chosen after this set is fixed, subject only to (C5). -/
theorem exists_first {ι : Type*} [Countable ι] (N : ι → Set Bits)
    (hN : ∀ i, law (N i) = 0) :
    ∃ F : Set Bits, IsClosed F ∧ IsNowhereDense F ∧ 3 / 4 ≤ law F ∧
      (∀ i, Disjoint F (N i)) ∧ ∀ φ : Bits → Bool, ContinuousOn φ Fᶜ → FirstStep F φ := by
  obtain ⟨F,hF,hd,hm,havoid⟩ := exists_closed_avoiding law N hN
  exact ⟨F,hF,hd,hm,havoid,fun _ hφ => firstStep hF hd hm hφ⟩

/-- The constant false branch witnesses the general successor rules.
This makes no choice of a branch for any later construction. -/
theorem exists_first_zero {ι : Type*} [Countable ι] (N : ι → Set Bits)
    (hN : ∀ i, law (N i) = 0) :
    ∃ F : Set Bits, (∀ i, Disjoint F (N i)) ∧ FirstStep F (fun _ => false) := by
  obtain ⟨F,_,_,_,havoid,h⟩ := exists_first N hN
  exact ⟨F,havoid,h _ continuous_const.continuousOn⟩

theorem first_zero : ∃ F : Set Bits, FirstStep F (fun _ => false) := by
  obtain ⟨F,_,h⟩ := exists_first_zero (fun _ : Unit => ∅) (fun _ => measure_empty)
  exact ⟨F,h⟩

end
end Haydon.Cantor

#print axioms Haydon.Cantor.Bits
#print axioms Haydon.Cantor.fair
#print axioms Haydon.Cantor.fair_probability
#print axioms Haydon.Cantor.fair_singleton
#print axioms Haydon.Cantor.law
#print axioms Haydon.Cantor.probability
#print axioms Haydon.Cantor.regular
#print axioms Haydon.Cantor.innerRegular
#print axioms Haydon.Cantor.map_restrict
#print axioms Haydon.Cantor.finite_event
#print axioms Haydon.Cantor.cylinder
#print axioms Haydon.Cantor.cylinder_measurable
#print axioms Haydon.Cantor.cylinder_mass
#print axioms Haydon.Cantor.finite_event_mass
#print axioms Haydon.Cantor.Atomless
#print axioms Haydon.Cantor.atomless_of_map
#print axioms Haydon.Cantor.atomless
#print axioms Haydon.Cantor.null_singletons
#print axioms Haydon.Cantor.singleton_null
#print axioms Haydon.Cantor.FirstStep
#print axioms Haydon.Cantor.firstStep
#print axioms Haydon.Cantor.exists_first
#print axioms Haydon.Cantor.exists_first_zero
#print axioms Haydon.Cantor.first_zero
