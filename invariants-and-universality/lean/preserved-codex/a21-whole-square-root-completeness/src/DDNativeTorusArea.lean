import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option warningAsError true
open MeasureTheory Set
namespace ToralAbC.Nested.DualGauge.Native
theorem area_inner_rectangle (x y w h ε : ℝ) (hw : 0 < w) (hh : 0 < h)
    (he : 0 < ε) (hs : ε ≤ 1/4) :
    let M := (volume : Measure ℝ).prod volume
    let A := Ioc x (x+w) ×ˢ Ioc y (y+h)
    let B := Icc (x+ε*w) (x+(1-ε)*w) ×ˢ Icc (y+ε*h) (y+(1-ε)*h)
    (M (A \ B)).toReal ≤ (4*ε)*(M A).toReal := by
  intro M A B
  have hb : B ⊆ A := by
    intro u hu
    rcases hu with ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩⟩
    exact ⟨⟨by nlinarith,by nlinarith⟩,⟨by nlinarith,by nlinarith⟩⟩
  have hm : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hA : M A = ENNReal.ofReal w * ENNReal.ofReal h := by
    simp only [M,A,Measure.prod_prod,Real.volume_Ioc,add_sub_cancel_left]
  have hB : M B = ENNReal.ofReal ((1-2*ε)*w) * ENNReal.ofReal ((1-2*ε)*h) := by
    simp only [M,B,Measure.prod_prod,Real.volume_Icc]
    rw [show x+(1-ε)*w-(x+ε*w) = (1-2*ε)*w by ring,
      show y+(1-ε)*h-(y+ε*h) = (1-2*ε)*h by ring]
  have hfin : M A ≠ ⊤ := by rw [hA]; finiteness
  rw [measure_sdiff hb hm.nullMeasurableSet (ne_top_of_le_ne_top hfin (measure_mono hb)),
      ENNReal.toReal_sub_of_le (measure_mono hb) hfin, hA, hB]
  have hp : 0 ≤ 1-2*ε := by linarith
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw.le, ENNReal.toReal_ofReal hh.le,
    ENNReal.toReal_ofReal (mul_nonneg hp hw.le), ENNReal.toReal_ofReal (mul_nonneg hp hh.le)]
  have hee : 0 ≤ (4*ε^2)*(w*h) := by positivity
  nlinarith
theorem area_inner_rectangle_pullback {X : Type} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hf : MeasurePreserving f μ (((volume : Measure ℝ).prod volume).restrict U))
    (x y w h ε : ℝ) (hw : 0 < w) (hh : 0 < h) (he : 0 < ε) (hs : ε ≤ 1/4)
    (hU : Ioc x (x+w) ×ˢ Ioc y (y+h) ⊆ U) :
    let A := Ioc x (x+w) ×ˢ Ioc y (y+h)
    let B := Icc (x+ε*w) (x+(1-ε)*w) ×ˢ Icc (y+ε*h) (y+(1-ε)*h)
    (μ (f ⁻¹' A \ f ⁻¹' B)).toReal ≤ (4*ε)*(μ (f ⁻¹' A)).toReal := by
  intro A B
  have ha : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Ioc
  have hb : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hd := ha.diff hb
  rw [← preimage_sdiff, hf.measure_preimage hd.nullMeasurableSet,
    hf.measure_preimage ha.nullMeasurableSet, Measure.restrict_apply hd, Measure.restrict_apply ha,
    inter_eq_left.mpr (sdiff_subset.trans hU), inter_eq_left.mpr hU]
  exact area_inner_rectangle x y w h ε hw hh he hs
local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
abbrev Circle := AddCircle (1 : ℝ)
noncomputable def circleCoordinate (z : Circle) : ℝ :=
  (AddCircle.equivIoc 1 0 z : ℝ)
theorem circleCoordinate_mp :
    MeasurePreserving circleCoordinate (volume : Measure Circle) (volume.restrict (Ioc 0 1)) := by
  have hi : MeasurableEmbedding (Subtype.val : Ioc (0 : ℝ) (0 + 1) → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioc
  have hr : range (Subtype.val : Ioc (0 : ℝ) (0+1) → ℝ) = Ioc 0 1 := by
    ext x
    constructor
    · rintro ⟨⟨y,hy⟩,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨⟨x,by simpa using hx⟩,rfl⟩
  have hc : MeasurePreserving (Subtype.val : Ioc (0 : ℝ) (0+1) → ℝ)
      (Measure.comap Subtype.val volume) (volume.restrict (Ioc 0 1)) :=
    ⟨hi.measurable, (hi.map_comap volume).trans (congrArg volume.restrict hr)⟩
  exact hc.comp (AddCircle.measurePreserving_equivIoc 1)
noncomputable def torusCoordinates : Circle × Circle → ℝ × ℝ :=
  Prod.map circleCoordinate circleCoordinate
theorem torusCoordinates_mp :
    MeasurePreserving torusCoordinates ((volume : Measure Circle).prod volume)
      (((volume : Measure ℝ).prod volume).restrict (Ioc 0 1 ×ˢ Ioc 0 1)) := by
  rw [← Measure.prod_restrict]
  exact circleCoordinate_mp.prod circleCoordinate_mp
theorem torus_area_inner (x y w h ε : ℝ) (hw : 0 < w) (hh : 0 < h)
    (he : 0 < ε) (hs : ε ≤ 1/4) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : x+w ≤ 1) (hY : y+h ≤ 1) :
    let μ := (volume : Measure Circle).prod volume
    let A := torusCoordinates ⁻¹' (Ioc x (x+w) ×ˢ Ioc y (y+h))
    let B := torusCoordinates ⁻¹'
      (Icc (x+ε*w) (x+(1-ε)*w) ×ˢ Icc (y+ε*h) (y+(1-ε)*h))
    (μ (A \ B)).toReal ≤ (4*ε)*(μ A).toReal := by
  apply area_inner_rectangle_pullback torusCoordinates_mp x y w h ε hw hh he hs
  rintro z ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
  exact ⟨⟨lt_of_le_of_lt hx h₁,h₂.trans hX⟩,⟨lt_of_le_of_lt hy h₃,h₄.trans hY⟩⟩
#print axioms torus_area_inner
#print axioms torusCoordinates_mp
#print axioms area_inner_rectangle_pullback
#print axioms area_inner_rectangle
end ToralAbC.Nested.DualGauge.Native

