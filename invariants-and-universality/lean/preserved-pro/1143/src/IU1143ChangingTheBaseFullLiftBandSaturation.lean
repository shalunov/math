module

public import MarkedSignedCoordinateL1
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ENNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
noncomputable section
variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- All finite positive laws in the original band with exactly the prescribed marginal. -/
abbrev AllFullBandLifts (G : I → Measure X) (p : X → Y) (μ : Measure Y) :=
  {u : SourcePositiveL1 G // u.1.map p = μ}

def allFullBandLiftLaw (G : I → Measure X) (p : X → Y) (μ : Measure Y)
    (u : AllFullBandLifts G p μ) : Measure X := u.1.1

instance allFullBandLiftLaw_finite (G : I → Measure X) (p : X → Y) (μ : Measure Y)
    (u : AllFullBandLifts G p μ) : IsFiniteMeasure (allFullBandLiftLaw G p μ u) :=
  u.1.2.1

theorem allFullBandLiftLaw_complete (G : I → Measure X) (p : X → Y) (μ : Measure Y) :
    GeneratedCompleteLiftFamily (allFullBandLiftLaw G p μ) p μ := by
  intro w hw hwG hwμ
  have h : CountablyGeneratedAC G w := hwG.of_generators fun u => u.1.2.2
  exact ⟨⟨⟨w,hw,h⟩,hwμ⟩,rfl⟩

/-- Adding a single full lift makes the marginal equivalent to the base measure.
The normalizing density is then strictly positive almost everywhere for the
enlarged law. The resulting one full lift dominates the given law in AC order. -/
theorem fullLift_dominates (G : I → Measure X) {p : X → Y} (hp : Measurable p)
    (μ : Measure Y) [IsFiniteMeasure μ] (v : AllFullBandLifts G p μ)
    (w : Measure X) [IsFiniteMeasure w] (hw : CountablyGeneratedAC G w)
    (hwμ : w.map p ≪ μ) :
    ∃ u : AllFullBandLifts G p μ, w ≪ allFullBandLiftLaw G p μ u := by
  let : IsFiniteMeasure v.1.1 := v.1.2.1
  let r := w + v.1.1
  let b := r.map p
  have hb : b = w.map p + μ := (Measure.map_add _ _ hp).trans
    (congrArg (fun a : Measure Y => w.map p + a) v.2)
  have hμb : μ ≪ b := by
    rw [hb]
    exact (Measure.le_add_left le_rfl).absolutelyContinuous
  have hbμ : b ≪ μ := by
    rw [hb]
    exact hwμ.add_left (Measure.AbsolutelyContinuous.refl _)
  let l := baseDensityRow p b r μ
  have hl : l.map p = μ := baseDensityRow_map hp (ρ := r) rfl hμb
  have hg : CountablyGeneratedAC G l :=
    (hw.add v.1.2.2).trans_ac (baseDensityRow_AC p b r μ)
  refine ⟨⟨⟨l,measure_solidHull_finite hp hl.le,hg⟩,hl⟩,?_⟩
  have hpos : ∀ᵐ y ∂b, 0 < μ.rnDeriv b y := hbμ.ae_le (Measure.rnDeriv_pos hμb)
  have hpull : ∀ᵐ x ∂r, 0 < μ.rnDeriv b (p x) := ae_of_ae_map hp.aemeasurable hpos
  have hr : r ≪ l :=
    withDensity_absolutelyContinuous' ((Measure.measurable_rnDeriv μ b).comp hp).aemeasurable
      (hpull.mono fun _ hx => hx.ne')
  exact (Measure.le_add_right le_rfl).absolutelyContinuous.trans hr

/-- Full lifts generate precisely the original band, including for
uncountably many original references. -/
theorem allFullBandLiftLaw_same_generatedBand (G : I → Measure X) {p : X → Y}
    (hp : Measurable p) (μ : Measure Y) [IsFiniteMeasure μ] (v : AllFullBandLifts G p μ)
    (hAC : ∀ w : Measure X,IsFiniteMeasure w → CountablyGeneratedAC G w → w.map p ≪ μ)
    (w : Measure X) [IsFiniteMeasure w] :
    CountablyGeneratedAC (allFullBandLiftLaw G p μ) w ↔ CountablyGeneratedAC G w := by
  constructor
  · exact fun h => h.of_generators fun u => u.1.2.2
  · intro h
    obtain ⟨u,hu⟩ := fullLift_dominates G hp μ v w h (hAC w inferInstance h)
    exact (CountablyGeneratedAC.generator (allFullBandLiftLaw G p μ) u).trans_ac hu

#print axioms fullLift_dominates
#print axioms allFullBandLiftLaw_complete
#print axioms allFullBandLiftLaw_same_generatedBand
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
