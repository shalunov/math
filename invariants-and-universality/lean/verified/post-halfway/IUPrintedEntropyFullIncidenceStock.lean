module
public import IUPrintedEntropyRatioBudgetStock
public import IUPrintedEntropyFiniteBankStock
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal Classical Topology
open Filter MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X]

def actualIncidence (I : Set (EntropyAllowed X)) : Set (I×X) :=
  {p | p.2∈p.1.val.val}

/-- The product-measurable version is an exact witness of measurability in the completion. -/
structure FullEntropyBank (π : Measure X) (I : Set (EntropyAllowed X)) where
  space : MeasurableSpace I
  law : @Measure I space
  prob : @IsProbabilityMeasure I space law
  version : Set (I×X)
  version_measurable : letI := space; MeasurableSet version
  same : letI := space; actualIncidence I =ᵐ[law.prod π] version

namespace FullEntropyBank
variable {I : Set (EntropyAllowed X)} {π : Measure X}

def ofCompleted [m : MeasurableSpace I] (ν : Measure I) [IsProbabilityMeasure ν]
    (h : NullMeasurableSet (actualIncidence I) (ν.prod π)) : FullEntropyBank π I :=
  ⟨m,ν,inferInstance,Classical.choose h,(Classical.choose_spec h).1,(Classical.choose_spec h).2⟩

theorem incidence_completed (B : FullEntropyBank π I) :
    letI := B.space; NullMeasurableSet (actualIncidence I) (B.law.prod π) :=
  ⟨B.version,B.version_measurable,B.same⟩

def coverENN (B : FullEntropyBank π I) (x : X) : ℝ≥0∞ :=
  letI := B.space
  B.law ((fun j=> (j,x)) ⁻¹' B.version)

def cover (B : FullEntropyBank π I) (x : X) : ℝ := (B.coverENN x).toReal

theorem coverENN_le (B : FullEntropyBank π I) (x : X) : B.coverENN x≤1 := by
  let _ : MeasurableSpace I := B.space
  let _ : IsProbabilityMeasure B.law := B.prob
  exact (measure_mono (subset_univ _)).trans_eq measure_univ

theorem cover_bounds (B : FullEntropyBank π I) (x : X) : 0≤B.cover x ∧ B.cover x≤1 :=
  ⟨ENNReal.toReal_nonneg, by
    simpa only [cover,ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (B.coverENN_le x)⟩

theorem cover_measurable (B : FullEntropyBank π I) : Measurable B.cover := by
  let _ : MeasurableSpace I := B.space
  let _ : IsProbabilityMeasure B.law := B.prob
  exact (measurable_measure_prodMk_right (μ:=B.law) B.version_measurable).ennreal_toReal

theorem cover_reads_completed_incidence (B : FullEntropyBank π I) [IsProbabilityMeasure π] :
    letI := B.space
    ∀ᵐ x ∂π, B.coverENN x = B.law {j | x∈j.val.val} := by
  let _ : MeasurableSpace I := B.space
  let _ : IsProbabilityMeasure B.law := B.prob
  have hS : ∀ᵐ z ∂π.prod B.law, (z.swap∈actualIncidence I) = (z.swap∈B.version) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae B.same
  filter_upwards [Measure.ae_ae_of_ae_prod hS] with x hx
  change B.law ((fun j=>(j,x)) ⁻¹' B.version) = B.law {j | x∈j.val.val}
  exact (measure_congr hx).symm

theorem ratio_budget (B : FullEntropyBank π I) [IsProbabilityMeasure π]
    {b : X→ℝ} (hb : IsReciprocalCertificate π I b) :
    ∫⁻ x, ENNReal.ofReal (B.cover x/b x) ∂π ≤ 1 := by
  let _ : MeasurableSpace I := B.space
  let _ : IsProbabilityMeasure B.law := B.prob
  let g (x : X) := ENNReal.ofReal ((b x)⁻¹)
  let F (z : I×X) := B.version.indicator (fun z=>g z.2) z
  have hg : Measurable g := hb.1.inv.ennreal_ofReal
  have hF : Measurable F := (hg.comp measurable_snd).indicator B.version_measurable
  have hSect : ∀ᵐ j ∂B.law, j.val.val =ᵐ[π] (Prod.mk j ⁻¹' B.version) := Measure.ae_ae_of_ae_prod B.same
  calc
    _ = ∫⁻ x, B.coverENN x*g x ∂π := by
      apply lintegral_congr
      intro x
      rw [div_eq_mul_inv,ENNReal.ofReal_mul (B.cover_bounds x).1,cover,
        ENNReal.ofReal_toReal ((B.coverENN_le x).trans_lt ENNReal.one_lt_top).ne]
    _ = ∫⁻ x, ∫⁻ j, F (j,x) ∂B.law ∂π := by
      apply lintegral_congr
      intro x
      let V := (fun j : I=>(j,x)) ⁻¹' B.version
      have hV : MeasurableSet V := B.version_measurable.preimage (measurable_id.prodMk measurable_const)
      have hE (j : I) : F (j,x)=V.indicator (fun _=>g x) j := rfl
      simp only [hE,lintegral_indicator_const hV,coverENN,V,mul_comm] 
    _ = ∫⁻ z, F z ∂B.law.prod π := (lintegral_prod_symm' F hF).symm
    _ = ∫⁻ j, ∫⁻ x, F (j,x) ∂π ∂B.law := lintegral_prod F hF.aemeasurable
    _ ≤ 1 := by
      have h : ∫⁻ j, ∫⁻ x, F (j,x) ∂π ∂B.law ≤ ∫⁻ _ : I, (1:ℝ≥0∞) ∂B.law := by
        apply lintegral_mono_ae
        filter_upwards [hSect] with j hj
        let V := Prod.mk j ⁻¹' B.version
        have hE (x : X) : F (j,x)=V.indicator g x := rfl
        have hgEq : (fun x=>F (j,x)) =ᵐ[π] j.val.val.indicator g := by
          filter_upwards [hj] with x hx
          rw [hE]
          change (x∈j.val.val) = (x∈V) at hx
          by_cases h : x∈V
          · simp only [indicator_of_mem h,indicator_of_mem (hx.mpr h)]
          · simp only [indicator_of_notMem h,indicator_of_notMem (fun q=>h (hx.mp q))]
        rw [lintegral_congr_ae hgEq,lintegral_indicator j.val.property]
        exact hb.2.2 j.val j.property
      simpa only [lintegral_const,measure_univ,mul_one] using h

theorem certificate_le_cost (B : FullEntropyBank π I) [IsProbabilityMeasure π]
    {b : X→ℝ} (hb : IsReciprocalCertificate π I b) :
    functionEntropy π b ≤ functionEntropy π B.cover :=
  functionEntropy_le_of_ratio_budget π B.cover_measurable hb.1 (fun x=>(B.cover_bounds x).1)
    (fun x=>(B.cover_bounds x).2) hb.2.1 (B.ratio_budget hb)

end FullEntropyBank
end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.FullEntropyBank.cover_reads_completed_incidence
#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.FullEntropyBank.certificate_le_cost
