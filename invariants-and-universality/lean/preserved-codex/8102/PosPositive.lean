import PosDetect
import PosRN

open Set MeasureTheory
namespace FD

variable {X : ℕ → Type} [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)]
    {E : ∀ i, Setoid (X i)} {h : ℕ} {S : Set (Q E univ)}

def CategoryTail (E : ∀ i, Setoid (X i)) (h : ℕ) :=
  ∀ i ≥ h, ∀ A : Set (X i), MeasurableSet A →
    (∀ x y, (E i).r x y → x ∈ A → y ∈ A) → IsMeagre A ∨ IsMeagre Aᶜ

section Category
variable [∀ i, Nonempty (X i)]

theorem category_detect (b : CBE E) (er : CategoryTail E h)
    (hs : BaireMeasurableSet (q E ⁻¹' S)) : Detected (catSmall X) E h S :=
  (detect b (fun i hi => cat_erg (er i hi)) (cat_approx hs) (cat_approx hs.compl)).1

theorem category_cover (b : CBE E) (er : CategoryTail E h)
    (hs : IsMeagre (q E ⁻¹' S)) : Cover (catSmall X) E S :=
  (category_detect b er hs.baireMeasurableSet).null_cover hs
end Category

def MeasureTail (E : ∀ i, Setoid (X i)) (μ : ∀ i, Measure (X i)) (h : ℕ) :=
  ∀ i ≥ h, ∀ A : Set (X i), MeasurableSet A →
    (∀ x y, (E i).r x y → x ∈ A → y ∈ A) → μ i A = 0 ∨ μ i Aᶜ = 0

variable {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]

theorem measure_detect (b : CBE E) (er : MeasureTail E μ h)
    (hs : NullMeasurableSet (q E ⁻¹' S) (law μ univ)) : Detected (msSmall μ) E h S :=
  (detect b (fun i hi => ms_erg μ (er i hi))
    (measure_approx _ hs) (measure_approx _ hs.compl)).1

theorem measure_cover (b : CBE E) (er : MeasureTail E μ h)
    (hs : law μ univ (q E ⁻¹' S) = 0) : Cover (msSmall μ) E S :=
  (measure_detect b er (.of_null hs)).null_cover hs

theorem completed_cover (b : CBE E) (er : MeasureTail E μ h) :
    PullCover E μ h (qComplete E μ) := by
  intro A ha
  obtain ⟨H,hb,hc,_⟩ := measure_detect (S := A) b er ha
  exact ⟨H,hb,hc⟩

/-- Both quotient laws, all finite comparison measures, exact head RN derivative. -/
theorem positive_density (b : CBE E) (er : MeasureTail E μ h) :
    BothHeadFormula E μ h :=
  quotient_density E μ h (completed_cover b er)

#print axioms category_detect
#print axioms category_cover
#print axioms measure_detect
#print axioms measure_cover
#print axioms completed_cover
#print axioms positive_density
end FD
