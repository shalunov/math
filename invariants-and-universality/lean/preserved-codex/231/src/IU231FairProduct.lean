import IU231ProductMaps
import IUPrimeExtensionRawResampling
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! Least-Supports.tex, §2.3.1, final fair Cantor specialization.
Read a single coordinate of the book's normalized Haar law. Translation
invariance and Fubini identify its countable product with that same law. -/

open Set Function MeasureTheory
open InvariantsUniversality.PrimeExtension
open scoped Classical ENNReal

namespace InvariantsUniversality.Resampling

noncomputable section

def fairBitLaw : Measure Bool := JPCube.fairHaar.map (fun x => x 0)

instance : IsProbabilityMeasure fairBitLaw :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).mpr inferInstance

private theorem fairBitLaw_flip : fairBitLaw.map Bool.not = fairBitLaw := by
  let g := bitShift (fun _ => true)
  have hg : Measurable g := (shift_preserving _).measurable
  have inv : JPCube.fairHaar.map g = JPCube.fairHaar := (shift_preserving _).map_eq
  have eq : Bool.not ∘ (fun x : Cantor => x 0) = (fun x : Cantor => x 0) ∘ g := rfl
  have h0 : Measurable (fun x : Cantor => x 0) := measurable_pi_apply 0
  unfold fairBitLaw
  rw [Measure.map_map (measurable_of_countable Bool.not) h0,eq,
    ← Measure.map_map h0 hg,inv]

theorem fairBitLaw_true : fairBitLaw.real {true} = 1 / 2 := by
  have h : fairBitLaw.real ({true} : Set Bool)ᶜ = fairBitLaw.real {true} := by
    have e : Bool.not ⁻¹' ({true} : Set Bool) = ({true} : Set Bool)ᶜ := by
      ext b
      cases b <;> simp
    rw [← e,Measure.real,← Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton _),fairBitLaw_flip]
    rfl
  have total := measureReal_add_measureReal_compl (μ := fairBitLaw)
    (measurableSet_singleton true)
  rw [probReal_univ,h] at total
  linarith

theorem fairHaar_eq_infinitePi :
    JPCube.fairHaar = Measure.infinitePi (fun _ : ℕ => fairBitLaw) := by
  let P := Measure.infinitePi (fun _ : ℕ => fairBitLaw)
  have inv (t : Cantor) : P.map (bitShift t) = P := by
    let b (i : ℕ) (x : Bool) := if t i then !x else x
    have e : (fun i => fairBitLaw.map (b i)) = (fun _ : ℕ => fairBitLaw) := by
      funext i
      cases ht : t i
      · rw [show b i = id by funext x; simp [b,ht],Measure.map_id]
      · rw [show b i = Bool.not by funext x; simp [b,ht],fairBitLaw_flip]
    have m := Measure.infinitePi_map_pi (fun _ : ℕ => fairBitLaw)
      (f := b) (fun _ => measurable_of_countable _)
    rw [e] at m
    exact m
  ext U hU
  let D := {p : Cantor × Cantor | bitShift p.1 p.2 ∈ U}
  have mD : MeasurableSet D := continuous_bitShift.measurable hU
  have left (x : Cantor) : P (Prod.mk x ⁻¹' D) = P U := by
    change P (bitShift x ⁻¹' U) = P U
    rw [← Measure.map_apply (continuous_fixed_bitShift x).measurable hU, inv]
  have right (y : Cantor) : JPCube.fairHaar ((fun x => (x,y)) ⁻¹' D) =
      JPCube.fairHaar U := by
    have eq : (fun x => (x,y)) ⁻¹' D = bitShift y ⁻¹' U := by
      ext x
      change bitShift x y ∈ U ↔ bitShift y x ∈ U
      rw [bitShift_comm x y]
    rw [eq]
    exact (shift_preserving y).measure_preimage hU.nullMeasurableSet
  have h := (Measure.prod_apply_symm (μ := JPCube.fairHaar) (ν := P) mD).symm.trans
    (Measure.prod_apply mD)
  simpa only [left,right,lintegral_const,measure_univ,mul_one] using h

#print axioms fairBitLaw_true
#print axioms fairHaar_eq_infinitePi

end
end InvariantsUniversality.Resampling
