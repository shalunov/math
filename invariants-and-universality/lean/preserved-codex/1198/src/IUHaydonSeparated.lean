import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Koszmider and Silber, arXiv:2312.02750, Lemma 18, pp. 9–10.
The events at different split stages have separated indicator functions.
The last step also gives the conclusion in terms of generators modulo
null changes, using the definitions of absolute measured type from
CompactBanachMaharamMonotonicity. -/

open Set MeasureTheory TopologicalSpace
open scoped ENNReal symmDiff Cardinal

namespace Haydon

universe u v
variable {X : Type u} [mX : MeasurableSpace X] {μ : Measure X}
    {ι : Type v} [LinearOrder ι] {A : ι → Set X}

/-- The two differences are each at least 1/8. No finiteness of μ
is needed for the separation estimate. -/
theorem events_separated (hm : ∀ i, MeasurableSet (A i))
    (hl : ∀ i, 3 / 8 ≤ μ (A i)) (ho : ∀ i j, i < j → μ (A i ∩ A j) ≤ 1 / 4) :
    Pairwise fun i j => 1 / 4 ≤ μ (A i ∆ A j) := by
  have oneSide (i j : ι) (h : i ≠ j) : 1 / 8 ≤ μ (A i \ A j) := by
    have hcap : μ (A i ∩ A j) ≤ 1 / 4 := by
      rcases lt_or_gt_of_ne h with hlt | hgt
      · exact ho i j hlt
      · rw [inter_comm]
        exact ho j i hgt
    apply (ENNReal.add_le_add_iff_right (show (1 / 4 : ℝ≥0∞) ≠ ∞ by norm_num)).mp
    calc
      1 / 8 + 1 / 4 = (3 / 8 : ℝ≥0∞) := by
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
        norm_num
      _ ≤ μ (A i) := hl i
      _ = μ (A i \ A j) + μ (A i ∩ A j) := (measure_sdiff_add_inter _ (hm j)).symm
      _ ≤ _ := add_le_add le_rfl hcap
  intro i j hij
  rw [measure_symmDiff_eq (hm i).nullMeasurableSet (hm j).nullMeasurableSet]
  calc
    1 / 4 = (1 / 8 + 1 / 8 : ℝ≥0∞) := by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num
    _ ≤ _ := add_le_add (oneSide i j hij) (oneSide j i hij.symm)

variable [Uncountable ι] [IsFiniteMeasure μ]

/-- The real indicators in L¹ have pairwise distance at least 1/4.
A countable dense set would have to supply a distinct point for each
of their open balls of radius 1/8. -/
theorem not_separable_L1 (hm : ∀ i, MeasurableSet (A i))
    (hl : ∀ i, 3 / 8 ≤ μ (A i)) (ho : ∀ i j, i < j → μ (A i ∩ A j) ≤ 1 / 4) :
    ¬ SeparableSpace (Lp ℝ 1 μ) := by
  intro h
  let f (i : ι) : Lp ℝ 1 μ := indicatorConstLp 1 (hm i) (measure_ne_top μ _) (1 : ℝ)
  have hd : Pairwise fun i j => (1 : ℝ) / 4 ≤ dist (f i) (f j) := by
    intro i j hij
    have hreal := ENNReal.toReal_mono (measure_ne_top μ _) (events_separated hm hl ho hij)
    unfold f
    rw [dist_indicatorConstLp_eq_norm, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
    simpa [measureReal_def] using hreal
  obtain ⟨D,hD,hdense⟩ := exists_countable_dense (Lp ℝ 1 μ)
  have approx (i : ι) : ∃ z : D, dist (f i) z.val < 1 / 8 := by
    obtain ⟨z,hz,hdist⟩ := Metric.mem_closure_iff.mp (hdense (f i)) (1/8) (by norm_num)
    exact ⟨⟨z,hz⟩,hdist⟩
  choose g hg using approx
  have hinj : Function.Injective g := by
    intro i j e
    by_contra hne
    have hi := hg i
    rw [e] at hi
    have hj := hg j
    rw [dist_comm] at hj
    linarith [dist_triangle (f i) (g j).val (f j),hd hne]
  let _ : Countable D := hD.to_subtype
  exact not_countable hinj.countable

/-- Nonseparability for the symmetric-difference distance on events. -/
theorem not_separable_measure (hm : ∀ i, MeasurableSet (A i))
    (hl : ∀ i, 3 / 8 ≤ μ (A i)) (ho : ∀ i j, i < j → μ (A i ∩ A j) ≤ 1 / 4) :
    ¬ MeasureTheory.IsSeparable μ := by
  intro h
  let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let _ : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  let _ : SecondCountableTopology (Lp ℝ 1 μ) := inferInstance
  exact not_separable_L1 hm hl ho inferInstance

/-- The same generated σ-field and almost-everywhere convention as in
the book's definition of absolute measured generators. -/
def AbsoluteMeasuredGenerators (μ : Measure X) (S : Set (Set X)) : Prop :=
  (∀ V ∈ S, MeasurableSet V) ∧ ∀ E : Set X, MeasurableSet E →
    ∃ B : Set X, @MeasurableSet X (MeasurableSpace.generateFrom S) B ∧ E =ᵐ[μ] B

def absoluteMeasuredTypes (μ : Measure X) : Set Cardinal.{u} :=
  {κ | ∃ S : Set (Set X), AbsoluteMeasuredGenerators μ S ∧ Cardinal.mk S = κ}

noncomputable def absoluteMeasuredType (μ : Measure X) : Cardinal.{u} :=
  sInf (absoluteMeasuredTypes μ)

/-- If a countable family generated the measure algebra, all the
separated events would have representatives in one countably generated
σ-field. Their masses and pairwise overlaps survive the restriction. -/
theorem generators_uncountable (hm : ∀ i, MeasurableSet (A i))
    (hl : ∀ i, 3 / 8 ≤ μ (A i)) (ho : ∀ i j, i < j → μ (A i ∩ A j) ≤ 1 / 4)
    (S : Set (Set X)) (hS : AbsoluteMeasuredGenerators μ S) :
    ℵ₀ < Cardinal.mk S := by
  by_contra! hcount
  let m := MeasurableSpace.generateFrom S
  have hle : m ≤ mX := MeasurableSpace.generateFrom_le hS.1
  let _ : @MeasurableSpace.CountablyGenerated X m :=
    ⟨S,Cardinal.le_aleph0_iff_set_countable.mp hcount,rfl⟩
  choose B hB he using fun i => hS.2 (A i) (hm i)
  have hl' (i : ι) : 3 / 8 ≤ μ.trim hle (B i) := by
    rw [trim_measurableSet_eq hle (hB i), ← measure_congr (he i)]
    exact hl i
  have ho' (i j : ι) (h : i < j) : μ.trim hle (B i ∩ B j) ≤ 1 / 4 := by
    rw [trim_measurableSet_eq hle ((hB i).inter (hB j)),
      ← measure_congr (ae_eq_set_inter (he i) (he j))]
    exact ho i j h
  exact not_separable_measure (mX := m) (μ := μ.trim hle) hB hl' ho' inferInstance

theorem absoluteMeasuredType_uncountable (hm : ∀ i, MeasurableSet (A i))
    (hl : ∀ i, 3 / 8 ≤ μ (A i)) (ho : ∀ i j, i < j → μ (A i ∩ A j) ≤ 1 / 4) :
    ℵ₀ < absoluteMeasuredType μ := by
  have h : (absoluteMeasuredTypes μ).Nonempty := by
    let S : Set (Set X) := {E | MeasurableSet E}
    exact ⟨Cardinal.mk S,S,⟨fun _ hE => hE, fun E hE => ⟨E,
      MeasurableSpace.measurableSet_generateFrom hE,Filter.EventuallyEq.rfl⟩⟩,rfl⟩
  obtain ⟨S,hS,he⟩ := csInf_mem h
  exact (generators_uncountable hm hl ho S hS).trans_eq he

#print axioms events_separated
#print axioms not_separable_L1
#print axioms not_separable_measure
#print axioms generators_uncountable
#print axioms absoluteMeasuredType_uncountable
end Haydon
