module

public import PrintedCompactRadonKernel
public import Mathlib.Tactic.Tauto
import all PrintedCompactRadonKernel

@[expose] public section

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology CompactlySupported

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

noncomputable section

/-- Public continuity certificate for the original constant chart. The
formula of RadonKernelChartContinuous is used in the proof only. -/
theorem literalConstantCoinChart_continuous {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [MeasurableSpace T]
    (η : Measure T) : RadonKernelChartContinuous (fun _ : S => η) := by
  intro _
  exact continuous_const

section Projections
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The physical embedding forgets only the new base coordinate. -/
def forgetCoupledBase (p : (X × Y) × Z) : X × Z := (p.1.1, p.2)

theorem continuous_forgetCoupledBase :
    Continuous (forgetCoupledBase : (X × Y) × Z → X × Z) :=
  (continuous_fst.comp continuous_fst).prodMk continuous_snd

def coupledTargetBase (p : (X × Y) × Z) : Y := p.1.2

theorem continuous_coupledTargetBase :
    Continuous (coupledTargetBase : (X × Y) × Z → Y) :=
  continuous_snd.comp continuous_fst

end Projections

section Products
variable {X Y Z : Type*}
variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
variable [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]

local instance (priority := 10000) fullBorelPair {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] : MeasurableSpace (U × V) := borel _
local instance (priority := 10000) fullBorelPairSpace {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] : BorelSpace (U × V) := ⟨rfl⟩

/-- Ordinary Radon product with a finite probability coin factor.
The constant chart is continuous without any countable basis. -/
def coinProduct (α : Measure X) [IsFiniteMeasure α]
    (η : Measure Z) [IsProbabilityMeasure η] : Measure (X × Z) :=
  compactRadonChartLaw (fun _ : X => η) α (M := 1)
    (fun _ => by simp) (literalConstantCoinChart_continuous η)

instance coinProduct_regular (α : Measure X) [IsFiniteMeasure α]
    (η : Measure Z) [IsProbabilityMeasure η] : (coinProduct α η).Regular := by
  unfold coinProduct
  exact compactRadonChartLaw_regular (fun _ : X => η) α (M := 1)
    (fun _ => by simp) (literalConstantCoinChart_continuous η)

instance coinProduct_finite (α : Measure X) [IsFiniteMeasure α]
    (η : Measure Z) [IsProbabilityMeasure η] : IsFiniteMeasure (coinProduct α η) :=
  ⟨(isCompact_univ : IsCompact (univ : Set (X × Z))).measure_lt_top⟩

theorem coinProduct_rectangle (α : Measure X) [IsFiniteMeasure α] [α.Regular]
    (η : Measure Z) [IsProbabilityMeasure η] [η.Regular]
    (A : Set X) (hA : MeasurableSet A) (D : Set Z) (hD : IsCompact D) :
    coinProduct α η (A ×ˢ D) = α A * η D := by
  have h := compact_radon_chart_left_restrict (fun _ : X => η) α (M := 1)
    (fun _ => by simp) (literalConstantCoinChart_continuous η) A hA ((univ : Set X) ×ˢ D) (isCompact_univ.prod hD)
  change (coinProduct α η).restrict (Prod.fst ⁻¹' A) (univ ×ˢ D) =
    ∫⁻ x,η (compactRadonSection ((univ : Set X) ×ˢ D) x) ∂α.restrict A at h
  rw [Measure.restrict_apply ((isCompact_univ.prod hD).measurableSet)] at h
  have e : ((univ : Set X) ×ˢ D) ∩ Prod.fst ⁻¹' A = A ×ˢ D := by
    ext a
    simp only [Set.mem_inter_iff,Set.mem_prod,Set.mem_univ,true_and,Set.mem_preimage]
    exact and_comm
  have hsec (x : X) : compactRadonSection ((univ : Set X) ×ˢ D) x=D := by
    ext z
    simp [compactRadonSection]
  rw [e] at h
  simp only [hsec] at h
  rw [lintegral_const,Measure.restrict_apply_univ] at h
  exact h.trans (mul_comm _ _)

theorem coinProduct_map_fst (α : Measure X) [IsFiniteMeasure α] [α.Regular]
    (η : Measure Z) [IsProbabilityMeasure η] [η.Regular] :
    (coinProduct α η).map Prod.fst=α := by
  ext A hA
  rw [Measure.map_apply continuous_fst.measurable hA]
  have e : Prod.fst ⁻¹' A=A ×ˢ (univ : Set Z) := by ext x; simp
  rw [e,coinProduct_rectangle α η A hA univ isCompact_univ,measure_univ,mul_one]

def coupledSummand (α : Measure (X × Y)) [IsFiniteMeasure α] (A : Set X)
    (η : Measure Z) [IsProbabilityMeasure η] : Measure ((X × Y) × Z) :=
  coinProduct (α.restrict ((Prod.fst : X × Y → X) ⁻¹' A)) η

/-- The rectangle-mass formula of L690–694, for the actual joint
Radon law and the original coin factor. The two base coordinates
must stay *joint* here. -/
theorem coupledSummand_rectangle (α : Measure (X × Y)) [IsFiniteMeasure α] [α.Regular]
    (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (C : Set Y) (hC : MeasurableSet C) (D : Set Z) (hD : IsCompact D)
    (η : Measure Z) [IsProbabilityMeasure η] [η.Regular] :
    coupledSummand α A η ((B ×ˢ C) ×ˢ D)=α ((B ∩ A) ×ˢ C) * η D := by
  have hBprod : MeasurableSet (B ×ˢ C : Set (X × Y)) := by
    have e : (B ×ˢ C : Set (X × Y)) = Prod.fst ⁻¹' B ∩ Prod.snd ⁻¹' C := rfl
    rw [e]
    exact (continuous_fst.measurable hB).inter (continuous_snd.measurable hC)
  let _ : (α.restrict ((Prod.fst : X × Y → X) ⁻¹' A)).Regular :=
    Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
  have hCut : MeasurableSet ((Prod.fst : X × Y → X) ⁻¹' A) := continuous_fst.measurable hA
  unfold coupledSummand
  rw [coinProduct_rectangle _ η _ hBprod D hD,Measure.restrict_apply' hCut]
  have e : (B ×ˢ C : Set (X × Y)) ∩ Prod.fst ⁻¹' A=(B ∩ A) ×ˢ C := by
    ext p
    simp only [Set.mem_inter_iff,Set.mem_prod,Set.mem_preimage]
    tauto
  rw [e]

/-- The Riesz integral identity characterizes the actual product, also
when the input law has no regularity certificate. -/
theorem coinProduct_integral (a : Measure X) [IsFiniteMeasure a]
    (η : Measure Z) [IsProbabilityMeasure η] (f : C(X × Z, ℝ)) :
    ∫ p, f p ∂coinProduct a η = ∫ x, (∫ z, f (x,z) ∂η) ∂a :=
  compactRadonChartLaw_integral (fun _ : X => η) a (M := 1)
    (fun _ => by simp) (literalConstantCoinChart_continuous η) f

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Forgetting the second base pushes the clipped joint product onto
the original source law. Test with continuous functions on the full
product and use the Riesz uniqueness theorem on regular measures. -/
theorem coupledSummand_map_forget (α : Measure (X × Y)) [IsFiniteMeasure α]
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : α.map Prod.fst = μ)
    (A : Set X) (hA : MeasurableSet A) (η : Measure Z) [IsProbabilityMeasure η] :
    (coupledSummand α A η).map forgetCoupledBase = coinProduct (μ.restrict A) η := by
  let a := α.restrict (Prod.fst ⁻¹' A)
  let r := coinProduct a η
  let p : (X × Y) × Z → X × Z := forgetCoupledBase
  have hp : Continuous p := continuous_forgetCoupledBase
  have ha : a.map Prod.fst = μ.restrict A := by
    rw [← hμ, Measure.restrict_map continuous_fst.measurable hA]
  let _ : (r.map p).InnerRegular := Measure.InnerRegular.map_of_continuous hp
  let _ : (r.map p).InnerRegularCompactLTTop :=
    ⟨fun _ h _ hr => Measure.InnerRegular.innerRegular h.1 _ hr⟩
  let _ : (r.map p).Regular := by infer_instance
  change r.map p = coinProduct (μ.restrict A) η
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g : C(X × Z, ℝ) := f.toContinuousMap
  let F : C((X × Y) × Z, ℝ) := ⟨fun w => g (p w), g.continuous.comp hp⟩
  let s (x : X) := ∫ z, g (x,z) ∂η
  have hs : Continuous s :=
    compact_radon_chart_continuous_integral (fun _ : X => η) (M := 1)
      (fun _ => by simp) (literalConstantCoinChart_continuous η) g
  calc
    ∫ x, f x ∂r.map p = ∫ w, F w ∂r :=
      integral_map hp.measurable.aemeasurable g.continuous.aestronglyMeasurable
    _ = ∫ w, s w.1 ∂a := coinProduct_integral a η F
    _ = ∫ x, s x ∂a.map Prod.fst :=
      (integral_map continuous_fst.measurable.aemeasurable hs.aestronglyMeasurable).symm
    _ = ∫ x, s x ∂μ.restrict A := by rw [ha]
    _ = ∫ x, f x ∂coinProduct (μ.restrict A) η :=
      (coinProduct_integral (μ.restrict A) η g).symm

end Products

section Pieces
variable {X Y : Type*}
variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
local instance (priority := 10000) pieceBorelPair {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] : MeasurableSpace (U × V) := borel _
local instance (priority := 10000) pieceBorelPairSpace {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] : BorelSpace (U × V) := ⟨rfl⟩

variable {J : Type*} {Z : J → Type*}
variable [∀ j,TopologicalSpace (Z j)] [∀ j,CompactSpace (Z j)] [∀ j,T2Space (Z j)]
variable [∀ j,MeasurableSpace (Z j)] [∀ j,BorelSpace (Z j)]

def sourcePieceLaws (μ : Measure X) [IsFiniteMeasure μ] (A : J → Set X)
    (η : ∀ j,Measure (Z j)) [∀ j,IsProbabilityMeasure (η j)] (j : J) : Measure (X × Z j) :=
  coinProduct (μ.restrict (A j)) (η j)

def targetPieceLaws (α : Measure (X × Y)) [IsFiniteMeasure α] (A : J → Set X)
    (η : ∀ j,Measure (Z j)) [∀ j,IsProbabilityMeasure (η j)] (j : J) : Measure ((X × Y) × Z j) :=
  coupledSummand α (A j) (η j)

end Pieces

#print axioms coinProduct_rectangle
#print axioms coinProduct_map_fst
#print axioms coupledSummand_rectangle
#print axioms coupledSummand_map_forget

end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
