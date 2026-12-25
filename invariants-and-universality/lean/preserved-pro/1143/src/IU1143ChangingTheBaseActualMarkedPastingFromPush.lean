module

public import Solution

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ENNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

open InvariantsAndUniversality.StatisticalExperiments

variable {S W B I J : Type*}
variable [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace B]
variable {G : I → Measure S} {H : J → Measure W}
variable {p : S → B} {q : W → B}
variable (F : PositiveBandArrow G H)

/-- An additive positive section that preserves the actual pushed
measures automatically intertwines all physical base restrictions.
This invokes no MarkedBasePasting assumption on the reconstructed map. -/
theorem positiveBandArrow_transport_restrict
    (hp : Measurable p) (hq : Measurable q)
    (hPush : ∀ (v : Measure S) [IsFiniteMeasure v], CountablyGeneratedAC G v →
      (F.map v).map q = v.map p)
    (u : Measure S) [IsFiniteMeasure u] (hu : CountablyGeneratedAC G u)
    (E : Set B) (hE : MeasurableSet E) :
    F.map (u.restrict (p ⁻¹' E)) = (F.map u).restrict (q ⁻¹' E) := by
  let a := u.restrict (p ⁻¹' E)
  let b := u.restrict (p ⁻¹' Eᶜ)
  have ha : CountablyGeneratedAC G a := hu.mono Measure.restrict_le_self
  have hb : CountablyGeneratedAC G b := hu.mono Measure.restrict_le_self
  have hPa := hPush a ha
  have hPb := hPush b hb
  have hnA : F.map a (q ⁻¹' Eᶜ) = 0 := by
    rw [← Measure.map_apply hq hE.compl,hPa,Measure.map_apply hp hE.compl]
    change u.restrict (p ⁻¹' E) (p ⁻¹' Eᶜ) = 0
    rw [Measure.restrict_apply (hp hE.compl),preimage_compl,compl_inter_self,measure_empty]
  have hnB : F.map b (q ⁻¹' E) = 0 := by
    rw [← Measure.map_apply hq hE,hPb,Measure.map_apply hp hE]
    change u.restrict (p ⁻¹' Eᶜ) (p ⁻¹' E) = 0
    rw [Measure.restrict_apply (hp hE),preimage_compl,inter_compl_self,measure_empty]
  have aZero : (F.map a).restrict ((q ⁻¹' E)ᶜ) = 0 :=
    Measure.restrict_eq_zero.mpr (by simpa only [preimage_compl] using hnA)
  have bZero : (F.map b).restrict (q ⁻¹' E) = 0 :=
    Measure.restrict_eq_zero.mpr hnB
  have aFull := Measure.restrict_add_restrict_compl (μ := F.map a) (hq hE)
  rw [aZero,add_zero] at aFull
  have he : a+b=u := by
    simpa only [a,b,preimage_compl] using
      (Measure.restrict_add_restrict_compl (μ := u) (hp hE))
  change F.map a = (F.map u).restrict (q ⁻¹' E)
  calc
    F.map a = ((F.map a).restrict (q ⁻¹' E)) + (F.map b).restrict (q ⁻¹' E) := by
      rw [aFull,bZero,add_zero]
    _ = (F.map (a+b)).restrict (q ⁻¹' E) := by rw [F.add,Measure.restrict_add]
    _ = _ := congrArg (fun v : Measure W => v.restrict (q ⁻¹' E)) (finiteDecoder_congr (D := F.map) _ _ he)

/-- In particular the literal base-pasting field of the published
marked law-family interface is a conclusion for rows of that map. -/
theorem positiveBandArrow_generatedRows_markedBasePasting
    (hp : Measurable p) (hq : Measurable q)
    (hPush : ∀ (v : Measure S) [IsFiniteMeasure v], CountablyGeneratedAC G v →
      (F.map v).map q = v.map p)
    {K : Type*} (P : K → Measure S) [∀ i, IsFiniteMeasure (P i)]
    (hP : ∀ i, CountablyGeneratedAC G (P i)) :
    MarkedBasePasting P (fun i => F.map (P i)) p q := by
  intro E hE y z w h
  have hpast := F.add ((P y).restrict (p ⁻¹' E)) ((P z).restrict (p ⁻¹' Eᶜ))
  rw [positiveBandArrow_transport_restrict F hp hq hPush (P y) (hP y) E hE,
    positiveBandArrow_transport_restrict F hp hq hPush (P z) (hP z) Eᶜ hE.compl] at hpast
  exact (finiteDecoder_congr (D := F.map) _ _ h).trans hpast

#print axioms positiveBandArrow_transport_restrict
#print axioms positiveBandArrow_generatedRows_markedBasePasting
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
