import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
namespace IUA41

variable {Z D : Type} [MeasurableSpace Z]

/-- Enumerated labels. The target D need not have any standard Borel
structure. Equality of two named labels must be testable. -/
structure Grid (Z D : Type) [MeasurableSpace Z] where
  valid : Z → ℕ → Prop
  name : Z → ℕ → D
  test : ∀ i, MeasurableSet {z | valid z i}
  compare : ∀ i j, MeasurableSet {z : Z × Z | name z.1 i = name z.2 j}
  unique : ∀ z i j, valid z i → valid z j → name z i = name z j → i = j

namespace Grid

variable (G : Grid Z D)

abbrev Slots (z : Z) := {i : ℕ // G.valid z i}

def label (z : Z) (i : G.Slots z) := G.name z i.val

theorem inject (z : Z) : Function.Injective (G.label z) := by
  intro i j e
  exact Subtype.ext (G.unique z _ _ i.property j.property e)

def active : Set (Z × ℕ) := {p | G.valid p.1 p.2}

theorem mactive : MeasurableSet G.active := by
  rw [show G.active = ⋃ i : ℕ, {p : Z × ℕ | p.1 ∈ {z | G.valid z i}} ∩
      {p | p.2 = i} by ext p; simp [active]]
  exact MeasurableSet.iUnion fun i => ((G.test i).preimage measurable_fst).inter
    (measurable_snd (measurableSet_singleton i))

def law (μ : Measure Z) : Measure (Z × ℕ) := (μ.prod Measure.count).restrict G.active

theorem active_ae (μ : Measure Z) : ∀ᵐ w ∂G.law μ, G.valid w.1 w.2 :=
  ae_restrict_mem G.mactive

theorem slice_ae {μ : Measure Z} {P : Z × ℕ → Prop} (h : ∀ᵐ w ∂G.law μ, P w) :
    ∀ᵐ z ∂μ, ∀ i, G.valid z i → P (z,i) := by
  have g := Measure.ae_ae_of_ae_prod ((ae_restrict_iff' G.mactive).mp h)
  exact g.mono fun _ hz => Measure.ae_count_iff.mp hz

def total (f : Z × ℕ → ℝ≥0∞) (z : Z) := ∑' i : G.Slots z, f (z,i.val)

theorem total_eq (f : Z × ℕ → ℝ≥0∞) (z : Z) :
    G.total f z = ∫⁻ i, G.active.indicator f (z,i) ∂Measure.count := by
  unfold total
  rw [lintegral_count]
  refine (tsum_subtype {i | G.valid z i} (fun i => f (z,i))).trans ?_
  exact tsum_congr fun i => by
    by_cases h : G.valid z i <;> simp [active,h]

theorem mtotal {f : Z × ℕ → ℝ≥0∞} (hf : Measurable f) : Measurable (G.total f) := by
  rw [funext (G.total_eq f)]
  exact (hf.indicator G.mactive).lintegral_prod_right'

theorem integral (μ : Measure Z) {f : Z × ℕ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w ∂G.law μ = ∫⁻ z, G.total f z ∂μ := by
  unfold law
  rw [← lintegral_indicator G.mactive, lintegral_prod _
    (hf.indicator G.mactive).aemeasurable]
  exact lintegral_congr_ae (Eventually.of_forall fun z => (G.total_eq f z).symm)

structure OK (μ : Measure Z) (R : Z → Z) : Prop where
  preserve : MeasurePreserving R μ μ
  same : ∀ z, range (G.label (R z)) = range (G.label z)

variable {G} {μ : Measure Z} {R S : Z → Z}

theorem idOK (G : Grid Z D) (μ : Measure Z) : G.OK μ id :=
  ⟨MeasurePreserving.id _, fun _ => rfl⟩

theorem OK.comp (s : G.OK μ S) (r : G.OK μ R) : G.OK μ (S ∘ R) :=
  ⟨s.preserve.comp r.preserve, fun z => (s.same (R z)).trans (r.same z)⟩

namespace OK
variable (h : G.OK μ R)

include h in
theorem match_exists (w : Z × ℕ) :
    ∃ j, G.valid w.1 w.2 → G.valid (R w.1) j ∧
      G.name w.1 w.2 = G.name (R w.1) j := by
  by_cases hw : G.valid w.1 w.2
  · have e : G.name w.1 w.2 ∈ range (G.label (R w.1)) := by
      rw [h.same]
      exact ⟨⟨w.2,hw⟩,rfl⟩
    obtain ⟨j,hj⟩ := e
    exact ⟨j.val, fun _ => ⟨j.property,hj.symm⟩⟩
  · exact ⟨0,fun H => (hw H).elim⟩

def idx (w : Z × ℕ) : ℕ := Nat.find (h.match_exists w)

theorem spec {z : Z} {i : ℕ} (hi : G.valid z i) :
    G.valid (R z) (h.idx (z,i)) ∧ G.name z i = G.name (R z) (h.idx (z,i)) :=
  Nat.find_spec (h.match_exists (z,i)) hi

theorem midx : Measurable h.idx := by
  apply measurable_from_prod_countable_left
  intro i
  apply measurable_find (p := fun z j => G.valid z i → G.valid (R z) j ∧
    G.name z i = G.name (R z) j) (fun z => h.match_exists (z,i))
  intro j
  simp_rw [imp_iff_not_or]
  exact (G.test i).compl.union (((G.test j).preimage h.preserve.measurable).inter
    ((G.compare i j).preimage (measurable_id.prodMk h.preserve.measurable)))

def nx (z : Z) (i : G.Slots z) : G.Slots (R z) :=
  ⟨h.idx (z,i.val), (h.spec i.property).1⟩

theorem label_nx (z : Z) (i : G.Slots z) :
    G.label (R z) (h.nx z i) = G.label z i := (h.spec i.property).2.symm

theorem bij (z : Z) : Function.Bijective (h.nx z) := by
  constructor
  · intro i j e
    apply G.inject z
    rw [← h.label_nx z i, ← h.label_nx z j,e]
  · intro j
    have e : G.label (R z) j ∈ range (G.label z) := by rw [← h.same]; exact mem_range_self _
    obtain ⟨i,hi⟩ := e
    exact ⟨i, G.inject _ ((h.label_nx z i).trans hi)⟩

def lift (w : Z × ℕ) := (R w.1,h.idx w)

theorem mlift : Measurable h.lift :=
  (h.preserve.measurable.comp measurable_fst).prodMk h.midx

theorem preserve_lift : MeasurePreserving h.lift (G.law μ) (G.law μ) := by
  refine ⟨h.mlift, ?_⟩
  ext U hU
  rw [Measure.map_apply h.mlift hU]
  let f : Z × ℕ → ℝ≥0∞ := U.indicator (fun _ => 1)
  have mf : Measurable f := measurable_const.indicator hU
  have eq : ∀ w, (h.lift ⁻¹' U).indicator (fun _ => (1 : ℝ≥0∞)) w = f (h.lift w) := by
    intro w; simp [f,Set.indicator,Set.mem_preimage]
  have H : ∀ V : Set (Z × ℕ), MeasurableSet V →
      G.law μ V = ∫⁻ w, V.indicator (fun _ => 1) w ∂G.law μ := by
    intro V mV
    rw [lintegral_indicator mV, setLIntegral_one]
  rw [H _ (h.mlift hU), H _ hU, funext eq]
  change (∫⁻ w, (f ∘ h.lift) w ∂G.law μ) = ∫⁻ w, f w ∂G.law μ
  rw [G.integral _ (mf.comp h.mlift), G.integral _ mf, ← h.preserve.lintegral_comp (G.mtotal mf)]
  exact lintegral_congr_ae (Eventually.of_forall fun z =>
    (Equiv.ofBijective _ (h.bij z)).tsum_eq (fun i => f (R z,i.val)))

end OK
end Grid
end IUA41
