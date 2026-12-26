import IU11121Codes

/-! The countable-additivity step in Carlson §4, Claims 2–4.
Stabilization and soundness for Boolean codes are explicit obligations.
An extension measure is constructed, never an input. -/
open Set MeasureTheory Filter Function
open scoped ENNReal
namespace IU11121.Carlson

def meetCode {A : Type} (p q : Code A) : Code A :=
  .neg (.join (fun i => if i = 0 then .neg p else .neg q))

theorem meet_value {A X : Type} (g : A → Set X) (p q : Code A) :
    value g (meetCode p q) = value g p ∩ value g q := by
  ext x
  simp only [meetCode,value,mem_compl_iff,mem_iUnion,mem_inter_iff,not_exists]
  constructor
  · intro h
    exact ⟨by simpa only [ite_true,value,mem_compl_iff,not_not] using h 0,
      by simpa only [ite_eq_right Nat.one_ne_zero,value,mem_compl_iff,not_not] using h 1⟩
  · intro h i
    split
    · exact fun hn => hn h.1
    · exact fun hn => hn h.2

variable {X A I Ω : Type} [MeasurableSpace Ω]

/-- The index can run through both supports and columns. The probability
space of the residual coordinates is identified with a fixed product.
The two eventual assertions are about code values on those products. -/
structure Readings (g : A → Set X) (L : Filter I) (μ : Measure Ω) where
  read : I → A → Set Ω
  measurable : ∀ i a, MeasurableSet (read i a)
  sound : ∀ c d, value g c = value g d →
    ∀ᶠ i in L, value (read i) c =ᵐ[μ] value (read i) d
  stable : ∀ c, ∃ r, ∀ᶠ i in L, μ (value (read i) c) = r

namespace Readings
variable {g : A → Set X} {L : Filter I} {μ : Measure Ω}
variable (R : Readings g L μ)
noncomputable section

abbrev events (f : A → Set X) := MeasurableSpace.generateFrom (range f)
def mass (s : Set X) (h : MeasurableSet[events g] s) : ℝ≥0∞ :=
  (R.stable ((coded g s).mp h).choose).choose

theorem computes (c : Code A) {s : Set X} (h : MeasurableSet[events g] s)
    (e : value g c = s) :
    ∀ᶠ i in L, μ (value (R.read i) c) = R.mass s h := by
  let d := (coded g s).mp h
  filter_upwards [R.sound c d.choose (e.trans d.choose_spec.symm),
    (R.stable d.choose).choose_spec] with i hi he
  exact (measure_congr hi).trans he

variable [L.NeBot]

theorem zero : R.mass ∅ (@MeasurableSet.empty X (events g)) = 0 := by
  obtain ⟨_,eq⟩ := (R.computes .zero (@MeasurableSet.empty X (events g)) rfl).exists
  exact eq.symm.trans measure_empty

variable [CountableInterFilter L]

theorem additive {f : ℕ → Set X} (hf : ∀ n, MeasurableSet[events g] (f n))
    (hd : Pairwise (Disjoint on f)) :
    R.mass (⋃ n, f n) (MeasurableSet.iUnion hf) = ∑' n, R.mass (f n) (hf n) := by
  choose c hc using fun n => (coded g (f n)).mp (hf n)
  have hu : value g (.join c) = ⋃ n, f n := by simp only [value,hc]
  have meas : ∀ᶠ i in L, ∀ n, μ (value (R.read i) (c n)) = R.mass (f n) (hf n) :=
    eventually_countable_forall.mpr fun n => R.computes _ _ (hc n)
  have dis : ∀ᶠ i in L, ∀ m n, m ≠ n →
      AEDisjoint μ (value (R.read i) (c m)) (value (R.read i) (c n)) := by
    apply eventually_countable_forall.mpr
    intro m
    apply eventually_countable_forall.mpr
    intro n
    by_cases e : m = n
    · exact Eventually.of_forall fun _ h => (h e).elim
    have he : value g (meetCode (c m) (c n)) = value g .zero := by
      rw [meet_value,hc,hc]
      exact disjoint_iff_inter_eq_empty.mp (hd e)
    filter_upwards [R.sound _ _ he] with i hi _
    rw [meet_value] at hi
    exact ae_eq_empty.mp hi
  obtain ⟨i,⟨h,he⟩,hn⟩ := (((R.computes _ (MeasurableSet.iUnion hf) hu).and meas).and dis).exists
  rw [← h,value]
  exact (measure_iUnion₀ (fun m n ne => hn m n ne)
    (fun n => (measurable_value _ (R.measurable i) (c n)).nullMeasurableSet)).trans (tsum_congr he)

def extension : @Measure X (events g) :=
  @Measure.ofMeasurable X (events g) R.mass R.zero (fun {_} h d => R.additive h d)

theorem extension_reads (c : Code A) :
    ∀ᶠ i in L, μ (value (R.read i) c) = R.extension (value g c) := by
  have h := (coded g (value g c)).mpr ⟨c,rfl⟩
  let _ := events g
  rw [extension,Measure.ofMeasurable_apply _ h]
  exact R.computes c h rfl

theorem on_generators (a : A) {r : ℝ≥0∞}
    (eq : ∀ᶠ i in L, μ (R.read i a) = r) : R.extension (g a) = r := by
  obtain ⟨_,he,h⟩ := ((R.extension_reads (.atom a)).and eq).exists
  exact he.symm.trans h

/-- The actual measure on the enlarged sigma algebra restricts to
the original product once the finite cylinder probabilities stabilize. -/
theorem extends_product {J B : Type} [MeasurableSpace B]
    {u : A → Set (J → B)} (T : Readings u L μ) (ν : Measure B) [IsProbabilityMeasure ν]
    (inc : (MeasurableSpace.pi : MeasurableSpace (J → B)) ≤ events u)
    (cyl : ∀ (s : Finset J) (t : J → Set B), (∀ j, MeasurableSet (t j)) →
      ∃ a, u a = (↑s : Set J).pi t ∧ ∀ᶠ i in L, μ (T.read i a) = ∏ j ∈ s, ν (t j)) :
    @Measure.map _ _ (events u) MeasurableSpace.pi id T.extension =
      Measure.infinitePi (fun _ : J => ν) := by
  apply Measure.eq_infinitePi
  intro s t mt
  obtain ⟨a,ha,h⟩ := cyl s t mt
  have mid : @Measurable _ _ (events u) MeasurableSpace.pi id := fun _ h => inc _ h
  rw [Measure.map_apply mid (MeasurableSet.pi s.countable_toSet (fun j _ => mt j)),
    preimage_id,← ha]
  exact T.on_generators a h

end
end Readings
end IU11121.Carlson
