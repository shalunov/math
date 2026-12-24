import IUPrimeExtensionResamplingIdeal
import Mathlib.MeasureTheory.Measure.Real

open Set Function Filter MeasureTheory MeasureTheory.Measure
open scoped Classical ENNReal
namespace InvariantsUniversality.PrimeExtension

theorem fairPair_resample_fixed_marginal (a : Cantor) {D : Set Cantor} (hD : MeasurableSet D) :
    fairPair ((fun p : CantorPair=>shiftResampling a p.1 p.2) ⁻¹' D) = JPCube.fairHaar D := by
  rw [Measure.prod_apply ((continuous_fixed_shiftResampling a).measurable hD)]
  have h (z : Cantor) : JPCube.fairHaar
      ((fun x => (z,x)) ⁻¹' ((fun p : CantorPair=>shiftResampling a p.1 p.2) ⁻¹' D)) =
      JPCube.fairHaar D := (shift_preserving (maskTape a z)).measure_preimage hD.nullMeasurableSet
  simp only [h,lintegral_const,measure_univ,mul_one]

theorem fairPair_rawShear_ae {S : Set CantorPair} (ms : MeasurableSet S)
    (h : ∀ᵐ p ∂fairPair,p∈S) : ∀ᵐ p ∂fairPair,rawShear p∈S := by
  have he := (ae_prod_iff_ae_ae (μ:=JPCube.fairHaar) (ν:=JPCube.fairHaar)
    (p:=fun p : CantorPair=>p.swap∈S) (measurable_swap ms))
  have hs : ∀ᵐ p : CantorPair ∂fairPair,p.swap∈S :=
    measurePreserving_swap.quasiMeasurePreserving.ae h
  have h' := (he.mp hs).mono (fun x hx => (shift_tendsto_ae x).eventually hx)
  have A : ∀ᵐ p : CantorPair ∂fairPair,rawShear p.swap∈S :=
    (ae_prod_iff_ae_ae ((rawShear.measurable.comp measurable_swap) ms)).mpr h'
  exact measurePreserving_swap.quasiMeasurePreserving.ae A

def measureAtLeast {Y : Type*} (f : Cantor→Y) (B : Set (Y×Y)) (q : ℝ) : Set Cantor :=
  {a | q≤fairPair.real (resampleEvent f B a)}

def measureMore {Y : Type*} (f : Cantor→Y) (B : Set (Y×Y)) (q : ℝ) : Set Cantor :=
  {a | q<fairPair.real (resampleEvent f B a)}

theorem measureIdeal_codes_exact {Y : Type*} [MeasurableSpace Y] {f : Cantor→Y}
    {F : Y→Y→Prop} (hF : Equivalence F)
    (mF : MeasurableSet {p : Y×Y | F p.1 p.2}) (mf : Measurable f) :
    (shiftIdeal (ae JPCube.fairHaar) shift_tendsto_ae f F hF).codes =
      measureAtLeast f {p : Y×Y | F p.1 p.2} 1 := by
  ext a
  change (∀ z,goodShift (ae JPCube.fairHaar) f F (maskTape (boolCode (bitsSupport a)) z)) ↔
    1≤fairPair.real (resampleEvent f {p : Y×Y | F p.1 p.2} a)
  rw [support_then_mask, ← goodShift_masks_all shift_tendsto_ae
    (f:=f) (F:=F) (fun {_ _ _} h g=>hF.trans h g) a]
  let S := resampleEvent f {p : Y×Y | F p.1 p.2} a
  have ms : MeasurableSet S := resampleEvent_borel mf mF a
  have he := (ae_prod_iff_ae_ae (μ:=JPCube.fairHaar) (ν:=JPCube.fairHaar)
    (p:=fun p=>p∈S) ms).symm
  refine he.trans ?_
  change S∈ae fairPair ↔ 1≤fairPair.real S
  have r := measureReal_add_measureReal_compl (μ := fairPair) ms
  rw [probReal_univ] at r
  rw [mem_ae_iff,← measureReal_eq_zero_iff]
  have non := measureReal_nonneg (μ:=fairPair) (s:=Sᶜ)
  constructor <;> intro h <;> linarith

theorem full_measure_class_from_allShifts {Y : Type*} [MeasurableSpace Y]
    {f : Cantor→Y} {F : Y→Y→Prop} (hf : Measurable f)
    (mF : MeasurableSet {p : Y×Y | F p.1 p.2})
    (h : ∀ t,goodShift (ae JPCube.fairHaar) f F t) :
    ∃ y : Y,∀ᵐ x ∂JPCube.fairHaar,F (f x) y := by
  let a : Cantor := fun _=>true
  let B : Set (Y×Y) := {p | F p.1 p.2}
  have m := resampleEvent_borel hf mF a
  have pair : ∀ᵐ p ∂fairPair,p∈resampleEvent f B a := by
    apply (ae_prod_iff_ae_ae m).mpr
    exact Eventually.of_forall (fun z=>h (maskTape a z))
  have raw := fairPair_rawShear_ae m pair
  have rp : ∀ᵐ p : CantorPair ∂fairPair,F (f p.2) (f p.1) := by
    apply raw.mono
    intro p hp
    change resampleRead f a (rawShear p)∈B at hp
    rw [resampleRead_rewrite_raw] at hp
    change F (f p.2) (f (rawRowSplice a p.1 p.2)) at hp
    have eq : rawRowSplice a p.1 p.2 = p.1 := by funext i; rfl
    rwa [eq] at hp
  have mR : MeasurableSet {p : CantorPair | F (f p.2) (f p.1)} :=
    mF.preimage ((hf.comp measurable_snd).prodMk (hf.comp measurable_fst))
  obtain ⟨z,hz⟩ := ((ae_prod_iff_ae_ae mR).mp rp).exists
  exact ⟨f z,hz⟩

end InvariantsUniversality.PrimeExtension
