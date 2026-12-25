module

public import IU1143ChangingTheBasePhysicalOriginalSlotSection
public import IU1143ChangingTheBaseGridCompletion
public import IU1143ChangingTheBaseNominalRadon
public import MeasureGeometry
public import IU1143ChangingTheBaseOriginalGridSameUFullBorelIntegralContinuity
public import IU1143ChangingTheBaseOriginalFiniteACRegularity
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Algebra.Order.Module.Basic

@[expose] public section

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

open InvariantsAndUniversality.StatisticalExperiments

noncomputable section

/-! §11.4.3 physical principal-slot receiver.
Source and host generator indices need not agree: the actual normalized
source is Unit and the host retains its old J. This is exactly the
PreservesPhysicalSingularity interface of physicalSourceSlotArrow_singular. -/

section OriginalPhysicalArrowRestriction

variable {S W I J : Type*} [MeasurableSpace S] [MeasurableSpace W]
variable {G : I → Measure S} {H : J → Measure W}

private theorem original_disjoint_restricted_measures
    (r : Measure S) {s t : Set S} (ht : MeasurableSet t) (h : Disjoint s t) :
    r.restrict s ⟂ₘ r.restrict t := by
  refine ⟨t, ht, ?_, ?_⟩
  · rw [Measure.restrict_apply ht, Set.inter_comm t s,
      Set.disjoint_iff_inter_eq_empty.mp h, measure_empty]
  · rw [Measure.restrict_apply ht.compl, Set.compl_inter_self, measure_empty]

/-- Actual same-reference cut lattice, using the native principal-slot
arrow's additivity and its previously supplied physical singularity. -/
theorem originalPhysicalArrow_sameReferenceRestrict_inter
    (F : PositiveBandArrow G H) (hF : PreservesPhysicalSingularity F)
    (r : Measure S) [IsFiniteMeasure r] (hr : CountablyGeneratedAC G r)
    {s t : Set S} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    F.map (r.restrict (s ∩ t)) =
      F.map (r.restrict s) ⊓ F.map (r.restrict t) := by
  let c := F.map (r.restrict (s ∩ t))
  let a := F.map (r.restrict (s \ t))
  let b := F.map (r.restrict (t \ s))
  let _ : IsFiniteMeasure c := F.finite _ (hr.mono Measure.restrict_le_self)
  have ha : c + a = F.map (r.restrict s) := by
    have h := F.add (r.restrict (s ∩ t)) (r.restrict (s \ t))
    exact h.symm.trans (finiteDecoder_congr (D := F.map) _ _
      (Measure.restrict_inter_add_sdiff s ht))
  have hb : c + b = F.map (r.restrict t) := by
    have eq : r.restrict (s ∩ t) + r.restrict (t \ s) = r.restrict t := by
      rw [Set.inter_comm s t, Measure.restrict_inter_add_sdiff t hs]
    exact (F.add _ _).symm.trans (finiteDecoder_congr (D := F.map) _ _ eq)
  have hDisj : Disjoint (s \ t) (t \ s) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hx.2 hy.1
  have hSing : a ⟂ₘ b := hF _ _ (hr.mono Measure.restrict_le_self)
    (hr.mono Measure.restrict_le_self) (original_disjoint_restricted_measures r (ht.diff hs) hDisj)
  change c = F.map (r.restrict s) ⊓ F.map (r.restrict t)
  rw [← ha, ← hb, finite_measure_common_inf_of_singular c a b hSing]

/-- Original same-law separator for the principal-slot arrow; the exact
accepted separator lemma reads the two complementary pieces of F.map r. -/
theorem originalPhysicalArrow_sameReference_hasPhysicalRead
    (F : PositiveBandArrow G H) (hF : PreservesPhysicalSingularity F)
    (r : Measure S) [IsFiniteMeasure r] (hr : CountablyGeneratedAC G r)
    {s : Set S} (hs : MeasurableSet s) :
    ∃ E : Set W, MeasurableSet E ∧ (F.map r).restrict E = F.map (r.restrict s) := by
  let a := F.map (r.restrict s)
  let b := F.map (r.restrict sᶜ)
  have hDisj : Disjoint s sᶜ := Set.disjoint_iff_inter_eq_empty.mpr (Set.inter_compl_self s)
  have hSep : a ⟂ₘ b := hF _ _ (hr.mono Measure.restrict_le_self)
    (hr.mono Measure.restrict_le_self) (original_disjoint_restricted_measures r hs.compl hDisj)
  have hSum : F.map r = a + b := by
    have hadd := F.add (r.restrict s) (r.restrict sᶜ)
    exact (finiteDecoder_congr (D := F.map) _ _
      (Measure.restrict_add_restrict_compl (μ := r) hs).symm).trans hadd
  have hSepL :=
    (dominated_sum_restrict_original_singular_separator hSep
      (le_rfl : a ≤ a) (le_rfl : b ≤ b)).1
  refine ⟨hSep.nullSetᶜ, hSep.measurableSet_nullSet.compl, ?_⟩
  rw [hSum]
  exact hSepL

end OriginalPhysicalArrowRestriction

#print axioms originalPhysicalArrow_sameReferenceRestrict_inter
#print axioms originalPhysicalArrow_sameReference_hasPhysicalRead


section LiteralNominalPhysicalSlot

variable {X Y Z W I J K : Type*}
variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
variable [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
variable [MeasurableSpace W]

local instance (priority := 10000) directPhysicalSlotPairBorelMS {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] : MeasurableSpace (U × V) := borel _
local instance (priority := 10000) directPhysicalSlotPairBorel {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] : BorelSpace (U × V) := ⟨rfl⟩

variable {G : I → Measure (X × Z)} {H : J → Measure W} {q : W → Y}
variable (F : PositiveBandArrow G H)
variable (hX : IsTopologicalBasis {C : Set X | IsClopen C})
variable (hY : IsTopologicalBasis {C : Set Y | IsClopen C})
variable (hZ : IsTopologicalBasis {C : Set Z | IsClopen C})

theorem originalSlotCoinSourceRectangle_marginal1143 (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    (η : Measure Z) [IsProbabilityMeasure η] [η.Regular]
    (A B : Set X) (hB : MeasurableSet B) (D : Set Z) (hD : IsCompact D) :
    ((coinProduct (μ.restrict A) η).restrict (B ×ˢ D)).map Prod.fst =
      (η D) • μ.restrict (B ∩ A) := by
  let _ : (μ.restrict A).Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
  ext E hE
  rw [Measure.map_apply continuous_fst.measurable hE,
    Measure.restrict_apply (continuous_fst.measurable hE)]
  have e : Prod.fst ⁻¹' E ∩ (B ×ˢ D)=(E ∩ B) ×ˢ D := by
    ext x
    simp only [Set.mem_preimage,Set.mem_inter_iff,Set.mem_prod]
    tauto
  rw [e,coinProduct_rectangle _ η _ (hE.inter hB) _ hD,Measure.restrict_apply (hE.inter hB),
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hE,inter_assoc,mul_comm]

/-! Exact original §11.4.3 source restriction and nominal target-cell law.
Use after the original channel and the literal nominal product declarations.
The base action is the published PositiveBandArrow; no host support choice
and no new kernel or finite-measure representation are introduced here. -/

section NominalProjectedOriginalCell

private theorem original_coin_smul_eq_nnreal {V : Type*} [MeasurableSpace V]
    (a : ℝ≥0∞) (ha : a ≠ ∞) (μ₀ : Measure V) :
    a • μ₀ = a.toNNReal • μ₀ := by
  ext S hS
  rw [Measure.smul_apply, Measure.smul_apply]
  change a * μ₀ S = (a.toNNReal : ℝ≥0∞) * μ₀ S
  rw [ENNReal.coe_toNNReal ha]

/-- Direct actual α-rectangle mass from the original section and channel.
The source receives B×D and the target read is C; the source cut A and
the joint α are held fixed throughout. -/
theorem original_sameNominalSummand_projectedPhysicalCell_mass [Nonempty K]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.Regular] {ν : Measure Y}
    [IsFiniteMeasure ν] [ν.Regular]
    (L : PositiveBandArrow (fun _ : K => μ) (fun _ : K => ν))
    (hChannel : ∀ (s : Measure (X × Z)) [IsFiniteMeasure s], CountablyGeneratedAC G s →
      (F.map s).map q = L.map (s.map Prod.fst))
    (α : Measure (X × Y)) [IsFiniteMeasure α] [α.Regular]
    (hα : ∀ U V, IsClopen U → IsClopen V → α (U ×ˢ V) = channelRestriction μ ν L U V)
    (A B : Clopens X) (C : Clopens Y) (D : Clopens Z)
    (η : Measure Z) [IsProbabilityMeasure η] [η.Regular]
    (hSrc : CountablyGeneratedAC G (coinProduct (μ.restrict A) η)) :
    let r := coinProduct (μ.restrict A) η
    ((F.map (r.restrict ((B : Set X) ×ˢ (D : Set Z)))).map q) (C : Set Y) =
      coupledSummand α A η ((((B : Set X) ×ˢ (C : Set Y)) ×ˢ (D : Set Z))) := by
  let r := coinProduct (μ.restrict A) η
  let V : Set (X × Z) := (B : Set X) ×ˢ (D : Set Z)
  let cut : Set X := (B : Set X) ∩ (A : Set X)
  let d := η (D : Set Z)
  have hd : d ≠ ∞ := measure_ne_top η _
  have hd₀ : (d.toNNReal : ℝ≥0∞) = d := ENNReal.coe_toNNReal hd
  have hSec : CountablyGeneratedAC G (r.restrict V) := hSrc.mono Measure.restrict_le_self
  have hRead : (r.restrict V).map Prod.fst = d • μ.restrict cut :=
    originalSlotCoinSourceRectangle_marginal1143 μ η (A : Set X) (B : Set X)
      B.isOpen.measurableSet (D : Set Z) D.isClosed.isCompact
  have hEq := hRead.trans (original_coin_smul_eq_nnreal d hd (μ.restrict cut))
  have hAct := (hChannel (r.restrict V) hSec).trans
    ((finiteDecoder_congr (D := L.map) _ _ hEq).trans (L.smul d.toNNReal _))
  have hRect : α (cut ×ˢ (C : Set Y)) = (L.map (μ.restrict cut)) (C : Set Y) :=
    hα cut (C : Set Y) (B.isClopen.inter A.isClopen) C.isClopen
  change ((F.map (r.restrict V)).map q) (C : Set Y) =
    coupledSummand α A η ((((B : Set X) ×ˢ (C : Set Y)) ×ˢ (D : Set Z)))
  calc
    ((F.map (r.restrict V)).map q) (C : Set Y) =
        (d.toNNReal • L.map (μ.restrict cut)) (C : Set Y) :=
      congrArg (fun m : Measure Y => m (C : Set Y)) hAct
    _ = d * (L.map (μ.restrict cut)) (C : Set Y) := by
      rw [Measure.smul_apply]
      change (d.toNNReal : ℝ≥0∞) * (L.map (μ.restrict cut)) (C : Set Y) = _
      rw [hd₀]
    _ = α (cut ×ˢ (C : Set Y)) * d := by rw [hRect, mul_comm]
    _ = coupledSummand α A η ((((B : Set X) ×ˢ (C : Set Y)) ×ˢ (D : Set Z))) :=
      (coupledSummand_rectangle α (A : Set X) (B : Set X)
        A.isOpen.measurableSet B.isOpen.measurableSet (C : Set Y) C.isOpen.measurableSet
        (D : Set Z) D.isClosed.isCompact η).symm

end NominalProjectedOriginalCell

#print axioms original_sameNominalSummand_projectedPhysicalCell_mass

/-! §11.4.3. Exact same-reference finite profile without a profile-law,
host-intersection or separator hypothesis. Insert at the original host
section with the literal nominal Radon and actual channel owners present.
The physical principal-slot arrow is the given original F.map. Its source
and target generator indices may differ. -/

section ActualSectionNominalProfile

open InvariantsAndUniversality.StatisticalExperiments

variable {ι : Type*} [Fintype ι]

/-- Every measurable version of the actual source-event section has the
same finite marked profile as the actual nominal Radon summand. This is
the exact representative-independence needed by the old marked isometry. -/
theorem original_physicalSlot_nominalMarkedProfile_of_versions [Nonempty K]
    (hSlotSingular : PreservesPhysicalSingularity F)
    {μ : Measure X} [IsFiniteMeasure μ] [μ.Regular] {ν : Measure Y}
    [IsFiniteMeasure ν] [ν.Regular]
    (L : PositiveBandArrow (fun _ : K => μ) (fun _ : K => ν))
    (hq : Measurable q)
    (hChannel : ∀ (s : Measure (X × Z)) [IsFiniteMeasure s], CountablyGeneratedAC G s →
      (F.map s).map q = L.map (s.map Prod.fst))
    (α : Measure (X × Y)) [IsFiniteMeasure α] [α.Regular]
    (hα : ∀ U V, IsClopen U → IsClopen V → α (U ×ˢ V) = channelRestriction μ ν L U V)
    (A : Clopens X) (η : Measure Z) [IsProbabilityMeasure η] [η.Regular]
    (hSrc : CountablyGeneratedAC G (coinProduct (μ.restrict A) η))
    (B : ι → Clopens X) (C : ι → Clopens Y) (D : ι → Clopens Z)
    (E : ι → Set W) (hE : ∀ i, MeasurableSet (E i))
    (hRead : ∀ i,
      let r := coinProduct (μ.restrict A) η
      (F.map r).restrict (E i) = F.map (r.restrict ((B i : Set X) ×ˢ (D i : Set Z)))) :
    let r := coinProduct (μ.restrict A) η
    (coupledSummand α A η).map
        (finiteClopenProfile (fun i => ((B i : Set X) ×ˢ (C i : Set Y)) ×ˢ (D i : Set Z))) =
      (F.map r).map (finiteClopenProfile (fun i => E i ∩ q ⁻¹' (C i : Set Y))) := by
  let r := coinProduct (μ.restrict A) η
  let m := F.map r
  let ρ := coupledSummand α A η
  let _ : IsFiniteMeasure m := F.finite r hSrc
  let _ : IsFiniteMeasure ρ := by
    dsimp only [ρ, coupledSummand]
    infer_instance
  let R (J₀ : Set (X × Z)) : Measure W := F.map (r.restrict J₀)
  let S (i : ι) : Set (X × Z) := (B i : Set X) ×ˢ (D i : Set Z)
  let T (i : ι) : Set ((X × Y) × Z) := ((B i : Set X) ×ˢ (C i : Set Y)) ×ˢ (D i : Set Z)
  have hR₀ : R Set.univ = m := by
    dsimp only [R, m]
    exact finiteDecoder_congr (D := F.map) _ _ Measure.restrict_univ
  have hMass (J : Finset ι) :
      ρ (⋂ i ∈ J, T i) = ((R (⋂ i ∈ J, S i)).map q) (⋂ i ∈ J, (C i : Set Y)) := by
    let BJ : Clopens X := ⟨⋂ i ∈ J, (B i : Set X),
      isClopen_biInter_finset (fun i _ => (B i).isClopen)⟩
    let CJ : Clopens Y := ⟨⋂ i ∈ J, (C i : Set Y),
      isClopen_biInter_finset (fun i _ => (C i).isClopen)⟩
    let DJ : Clopens Z := ⟨⋂ i ∈ J, (D i : Set Z),
      isClopen_biInter_finset (fun i _ => (D i).isClopen)⟩
    have hS : (⋂ i ∈ J, S i) = (BJ : Set X) ×ˢ (DJ : Set Z) := by
      ext x
      change (x ∈ ⋂ i ∈ J, ((B i : Set X) ×ˢ (D i : Set Z))) ↔
        x ∈ ((⋂ i ∈ J, (B i : Set X)) ×ˢ (⋂ i ∈ J, (D i : Set Z)))
      simp only [Set.mem_iInter, Set.mem_prod]
      exact ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
        fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩
    have hT : (⋂ i ∈ J, T i) = ((BJ : Set X) ×ˢ (CJ : Set Y)) ×ˢ (DJ : Set Z) := by
      ext x
      change (x ∈ ⋂ i ∈ J, (((B i : Set X) ×ˢ (C i : Set Y)) ×ˢ (D i : Set Z))) ↔
        x ∈ (((⋂ i ∈ J, (B i : Set X)) ×ˢ (⋂ i ∈ J, (C i : Set Y))) ×ˢ
          (⋂ i ∈ J, (D i : Set Z)))
      simp only [Set.mem_iInter, Set.mem_prod]
      exact ⟨fun h => ⟨⟨fun i hi => (h i hi).1.1, fun i hi => (h i hi).1.2⟩,
        fun i hi => (h i hi).2⟩, fun h i hi => ⟨⟨h.1.1 i hi, h.1.2 i hi⟩, h.2 i hi⟩⟩
    rw [hT, hS]
    exact (original_sameNominalSummand_projectedPhysicalCell_mass (F := F) (q := q)
      L hChannel α hα A BJ CJ DJ η hSrc).symm
  exact original_sameHost_markedProfile_from_projected_restrictions ρ m R T S E
    (fun i => (C i : Set Y))
    (fun i => (((B i).isClopen.prod (C i).isClopen).prod (D i).isClopen).isOpen.measurableSet)
    (fun i => ((B i).isClopen.prod (D i).isClopen).isOpen.measurableSet) hE
    (fun i => (C i).isOpen.measurableSet) hq hR₀
    (fun s t hs ht => originalPhysicalArrow_sameReferenceRestrict_inter F hSlotSingular r hSrc hs ht)
    hRead hMass

/-- Same actual α/A/η and F.map r, with all measurable host representatives
constructed from the original physical separator, not assumed. -/
theorem original_physicalSlot_nominalMarkedProfile_actual [Nonempty K]
    (hSlotSingular : PreservesPhysicalSingularity F)
    {μ : Measure X} [IsFiniteMeasure μ] [μ.Regular] {ν : Measure Y}
    [IsFiniteMeasure ν] [ν.Regular]
    (L : PositiveBandArrow (fun _ : K => μ) (fun _ : K => ν))
    (hq : Measurable q)
    (hChannel : ∀ (s : Measure (X × Z)) [IsFiniteMeasure s], CountablyGeneratedAC G s →
      (F.map s).map q = L.map (s.map Prod.fst))
    (α : Measure (X × Y)) [IsFiniteMeasure α] [α.Regular]
    (hα : ∀ U V, IsClopen U → IsClopen V → α (U ×ˢ V) = channelRestriction μ ν L U V)
    (A : Clopens X) (η : Measure Z) [IsProbabilityMeasure η] [η.Regular]
    (hSrc : CountablyGeneratedAC G (coinProduct (μ.restrict A) η))
    (B : ι → Clopens X) (C : ι → Clopens Y) (D : ι → Clopens Z) :
    let r := coinProduct (μ.restrict A) η
    ∃ E : ι → Set W, (∀ i, MeasurableSet (E i)) ∧
      (∀ i, (F.map r).restrict (E i) = F.map (r.restrict ((B i : Set X) ×ˢ (D i : Set Z)))) ∧
      (coupledSummand α A η).map
          (finiteClopenProfile (fun i => ((B i : Set X) ×ˢ (C i : Set Y)) ×ˢ (D i : Set Z))) =
        (F.map r).map (finiteClopenProfile (fun i => E i ∩ q ⁻¹' (C i : Set Y))) := by
  classical
  let r := coinProduct (μ.restrict A) η
  have hLocal (i : ι) :
      ∃ E : Set W, MeasurableSet E ∧
        (F.map r).restrict E = F.map (r.restrict ((B i : Set X) ×ˢ (D i : Set Z))) :=
    originalPhysicalArrow_sameReference_hasPhysicalRead F hSlotSingular r hSrc
      (((B i).isClopen.prod (D i).isClopen).isOpen.measurableSet)
  choose E hE hRead using hLocal
  exact ⟨E, hE, hRead, original_physicalSlot_nominalMarkedProfile_of_versions
    F hSlotSingular L hq hChannel α hα A η hSrc B C D E hE hRead⟩

end ActualSectionNominalProfile

#print axioms original_physicalSlot_nominalMarkedProfile_of_versions
#print axioms original_physicalSlot_nominalMarkedProfile_actual

omit [CompactSpace Y] in
/-- The actual source-slot host marginal is finite AC with respect to the
same original target Radon law, read through the same original channel. -/
theorem originalPhysicalSlotHostReferenceMarginal_regular1143 [Nonempty K]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.Regular] {ν : Measure Y}
    [IsFiniteMeasure ν] [ν.Regular]
    (L : PositiveBandArrow (fun _ : K => μ) (fun _ : K => ν))
    (hChannel : ∀ (s : Measure (X × Z)) [IsFiniteMeasure s], CountablyGeneratedAC G s →
      (F.map s).map q = L.map (s.map Prod.fst))
    (A : Clopens X) (η : Measure Z) [IsProbabilityMeasure η] [η.Regular]
    (hSrc : CountablyGeneratedAC G (coinProduct (μ.restrict A) η)) :
    ((F.map (coinProduct (μ.restrict A) η)).map q).Regular := by
  let _ : (μ.restrict A).Regular := Measure.Regular.restrict_of_measure_ne_top
    (measure_ne_top μ (A : Set X))
  have hCapture := (hChannel (coinProduct (μ.restrict A) η) hSrc).trans
    (finiteDecoder_congr (D := L.map) _ _ (coinProduct_map_fst (μ.restrict A) η))
  rw [hCapture]
  have hCut : CountablyGeneratedAC (fun _ : K => μ) (μ.restrict A) :=
    (CountablyGeneratedAC.generator _ (Classical.choice inferInstance)).mono Measure.restrict_le_self
  let _ : IsFiniteMeasure (L.map (μ.restrict A)) := L.finite _ hCut
  have hGenerated := L.mem (μ.restrict A) hCut
  obtain ⟨D, _, hD⟩ := hGenerated
  exact finiteAC_regular_of_finite_regular
    (hD.trans (Measure.absolutelyContinuous_sum_left fun _ : D => Measure.AbsolutelyContinuous.rfl))

/-! §11.4.3 actual arbitrary-Borel target marking for one original cell.
This is the same nominal law and same F.map r as the finite profile. The
host event is any version of the original physical restriction. -/

include hY in
theorem original_sameNominalCell_projectedFullBorel_eq_of_version [Nonempty K]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.Regular] {ν : Measure Y}
    [IsFiniteMeasure ν] [ν.Regular]
    (L : PositiveBandArrow (fun _ : K => μ) (fun _ : K => ν))
    (hq : Measurable q)
    (hChannel : ∀ (s : Measure (X × Z)) [IsFiniteMeasure s], CountablyGeneratedAC G s →
      (F.map s).map q = L.map (s.map Prod.fst))
    (α : Measure (X × Y)) [IsFiniteMeasure α] [α.Regular]
    (hα : ∀ U V, IsClopen U → IsClopen V → α (U ×ˢ V) = channelRestriction μ ν L U V)
    (A B : Clopens X) (C : Clopens Y) (D : Clopens Z)
    (η : Measure Z) [IsProbabilityMeasure η] [η.Regular]
    (hSrc : CountablyGeneratedAC G (coinProduct (μ.restrict A) η))
    (E : Set W)
    (hE : let r := coinProduct (μ.restrict A) η
      (F.map r).restrict E = F.map (r.restrict ((B : Set X) ×ˢ (D : Set Z)))) :
    let r := coinProduct (μ.restrict A) η
    (((F.map r).restrict (E ∩ q ⁻¹' (C : Set Y))).map q) =
      (((coupledSummand α A η).restrict (((B : Set X) ×ˢ (C : Set Y)) ×ˢ (D : Set Z))).map
        coupledTargetBase) := by
  let r := coinProduct (μ.restrict A) η
  let m := F.map r
  let ρ := coupledSummand α A η
  let S : Set ((X × Y) × Z) := ((B : Set X) ×ˢ (C : Set Y)) ×ˢ (D : Set Z)
  let _ : IsFiniteMeasure m := F.finite r hSrc
  let _ : IsFiniteMeasure ρ := by
    dsimp only [ρ, coupledSummand]
    infer_instance
  let _ : ρ.Regular := by
    dsimp only [ρ, coupledSummand]
    infer_instance
  have hπ : Measurable (coupledTargetBase : ((X × Y) × Z) → Y) :=
    continuous_coupledTargetBase.measurable
  let _ : (ρ.map coupledTargetBase).InnerRegular :=
    Measure.InnerRegular.map_of_continuous continuous_coupledTargetBase
  let _ : (ρ.map coupledTargetBase).Regular := regular_of_finite_innerRegular _
  let _ : (m.map q).Regular := originalPhysicalSlotHostReferenceMarginal_regular1143 (F := F) (q := q) L hChannel A η hSrc
  have hHostLe : (m.restrict (E ∩ q ⁻¹' (C : Set Y))).map q ≤ m.map q :=
    Measure.map_mono Measure.restrict_le_self hq
  have hNominalLe : (ρ.restrict S).map coupledTargetBase ≤ ρ.map coupledTargetBase :=
    Measure.map_mono Measure.restrict_le_self hπ
  let _ : ((m.restrict (E ∩ q ⁻¹' (C : Set Y))).map q).Regular :=
    finiteAC_regular_of_finite_regular hHostLe.absolutelyContinuous
  let _ : ((ρ.restrict S).map coupledTargetBase).Regular :=
    finiteAC_regular_of_finite_regular hNominalLe.absolutelyContinuous
  change (m.restrict (E ∩ q ⁻¹' (C : Set Y))).map q =
    (ρ.restrict S).map coupledTargetBase
  apply InvariantsAndUniversality.MeasureGeometry.finiteRegular_eq_of_clopen_basis _ _ hY
  intro T hT
  let CT : Clopens Y := C ⊓ ⟨T, hT⟩
  have hTm : MeasurableSet T := hT.isOpen.measurableSet
  have hCTm : MeasurableSet (CT : Set Y) := CT.isOpen.measurableSet
  have hHostSet : q ⁻¹' T ∩ (E ∩ q ⁻¹' (C : Set Y)) =
      q ⁻¹' (CT : Set Y) ∩ E := by
    ext w
    change (w ∈ q ⁻¹' T ∩ (E ∩ q ⁻¹' (C : Set Y))) ↔
      w ∈ q ⁻¹' ((C : Set Y) ∩ T) ∩ E
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    tauto
  have hNomSet : coupledTargetBase ⁻¹' T ∩ S =
      ((B : Set X) ×ˢ (CT : Set Y)) ×ˢ (D : Set Z) := by
    ext z
    change (z ∈ coupledTargetBase ⁻¹' T ∩
      (((B : Set X) ×ˢ (C : Set Y)) ×ˢ (D : Set Z))) ↔
      z ∈ (((B : Set X) ×ˢ ((C : Set Y) ∩ T)) ×ˢ (D : Set Z))
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, coupledTargetBase]
    tauto
  calc
    ((m.restrict (E ∩ q ⁻¹' (C : Set Y))).map q) T =
        m (q ⁻¹' T ∩ (E ∩ q ⁻¹' (C : Set Y))) :=
      (Measure.map_apply hq hTm).trans (Measure.restrict_apply (hq hTm))
    _ = m (q ⁻¹' (CT : Set Y) ∩ E) := congrArg (fun Q : Set W => m Q) hHostSet
    _ = ((m.restrict E).map q) (CT : Set Y) :=
      ((Measure.map_apply hq hCTm).trans (Measure.restrict_apply (hq hCTm))).symm
    _ = ((F.map (r.restrict ((B : Set X) ×ˢ (D : Set Z)))).map q) (CT : Set Y) :=
      congrArg (fun Q : Measure W => (Q.map q) (CT : Set Y)) hE
    _ = ρ (((B : Set X) ×ˢ (CT : Set Y)) ×ˢ (D : Set Z)) :=
      original_sameNominalSummand_projectedPhysicalCell_mass (F := F) (q := q) L hChannel α hα A B CT D η hSrc
    _ = ρ (coupledTargetBase ⁻¹' T ∩ S) :=
      congrArg (fun Q : Set ((X × Y) × Z) => ρ Q) hNomSet.symm
    _ = ((ρ.restrict S).map coupledTargetBase) T :=
      ((Measure.map_apply hπ hTm).trans (Measure.restrict_apply (hπ hTm))).symm

#print axioms original_sameNominalCell_projectedFullBorel_eq_of_version

/-! §11.4.3 literal same-U completion on the selected original nominal
summand. The global family of host reads is selected before any finite
support. The real U is built once from that family, then used unchanged
for arbitrary Borel target cuts and for the original lattice arrow. -/

open InvariantsAndUniversality.StatisticalExperiments

section ActualSectionSameUCompletion


include hX hY hZ in
theorem original_physicalSlot_sameNominalU_marked_lattice [Nonempty K]
    (hSlotSingular : PreservesPhysicalSingularity F)
    {μ : Measure X} [IsFiniteMeasure μ] [μ.Regular] {ν : Measure Y}
    [IsFiniteMeasure ν] [ν.Regular]
    (L : PositiveBandArrow (fun _ : K => μ) (fun _ : K => ν))
    (hq : Measurable q)
    (hChannel : ∀ (s : Measure (X × Z)) [IsFiniteMeasure s], CountablyGeneratedAC G s →
      (F.map s).map q = L.map (s.map Prod.fst))
    (α : Measure (X × Y)) [IsFiniteMeasure α] [α.Regular]
    (hα : ∀ U V, IsClopen U → IsClopen V → α (U ×ˢ V) = channelRestriction μ ν L U V)
    (A : Clopens X) (η : Measure Z) [IsProbabilityMeasure η] [η.Regular]
    (hSrc : CountablyGeneratedAC G (coinProduct (μ.restrict A) η)) :
    let r := coinProduct (μ.restrict A) η
    let ρ := coupledSummand α A η
    ∃ U : Lp ℝ 1 ρ →ₗᵢ[ℝ] Lp ℝ 1 (F.map r),
      (∀ (C : Set Y), MeasurableSet C → ∀ x,
        (∫ w in q ⁻¹' C, U x w ∂(F.map r)) =
          ∫ z in coupledTargetBase ⁻¹' C, x z ∂ρ) ∧
      Monotone U ∧ (∀ x, U |x| = |U x|) ∧
      (∀ x y, U (x ⊓ y) = U x ⊓ U y) ∧ (∀ x y, U (x ⊔ y) = U x ⊔ U y) := by
  classical
  let r := coinProduct (μ.restrict A) η
  let m := F.map r
  let ρ := coupledSummand α A η
  let _ : IsFiniteMeasure m := F.finite r hSrc
  let _ : IsFiniteMeasure ρ := by
    dsimp only [ρ, coupledSummand]
    infer_instance
  let _ : ρ.Regular := by
    dsimp only [ρ, coupledSummand]
    infer_instance
  have hReal (B : Clopens X) (D : Clopens Z) : ∃ E : Set W,
      MeasurableSet E ∧ m.restrict E = F.map (r.restrict ((B : Set X) ×ˢ (D : Set Z))) :=
    originalPhysicalArrow_sameReference_hasPhysicalRead F hSlotSingular r hSrc
      ((B.isClopen.prod D.isClopen).isOpen.measurableSet)
  choose read hReadMeas hReadEq using hReal
  let T := OriginalRadonGridCell1143 (X := X) (Y := Y) (Z := Z)
  let host (J : T) : Set W := read J.1 J.2.2 ∩ q ⁻¹' (J.2.1 : Set Y)
  have hNomMeas (J : T) : MeasurableSet (originalRadonGridCellSet1143 J) :=
    (originalRadonGridCell_clopen1143 J).isOpen.measurableSet
  have hHostMeas (J : T) : MeasurableSet (host J) :=
    (hReadMeas J.1 J.2.2).inter (hq J.2.1.isOpen.measurableSet)
  let u (J : T) := originalRadonEventLp1143 ρ (hNomMeas J)
  let v (J : T) := originalRadonEventLp1143 m (hHostMeas J)
  have hu (J : T) : (⇑(u J)) =ᵐ[ρ] (originalRadonGridCellSet1143 J).indicator (fun _ => (1 : ℝ)) :=
    originalRadonEventLp_ae1143 ρ (hNomMeas J)
  have hv (J : T) : (⇑(v J)) =ᵐ[m] (host J).indicator (fun _ => (1 : ℝ)) :=
    originalRadonEventLp_ae1143 m (hHostMeas J)
  have hProfile (J : Finset T) :
      ρ.map (finiteClopenProfile (fun i : ↥J => originalRadonGridCellSet1143 i.1)) =
        m.map (finiteClopenProfile (fun i : ↥J => host i.1)) :=
    original_physicalSlot_nominalMarkedProfile_of_versions (F := F) (q := q) hSlotSingular L hq hChannel α hα A η hSrc
      (fun i : ↥J => i.1.1) (fun i : ↥J => i.1.2.1) (fun i : ↥J => i.1.2.2)
      (fun i : ↥J => read i.1.1 i.1.2.2)
      (fun i => hReadMeas i.1.1 i.1.2.2) (fun i => hReadEq i.1.1 i.1.2.2)
  have hDense : DenseRange (Finsupp.linearCombination ℝ u) :=
    originalRadonGridLpCombination_dense1143 hX hY hZ ρ
  obtain ⟨U, hU, _⟩ := original_gridLp_uniqueIsometry_of_actual_profiles ρ m originalRadonGridCellSet1143 host
    hNomMeas hHostMeas u v hu hv hProfile hDense
  have hπ : Measurable (coupledTargetBase : ((X × Y) × Z) → Y) :=
    continuous_coupledTargetBase.measurable
  have hMarked (C : Set Y) (hC : MeasurableSet C) (x : Lp ℝ 1 ρ) :
      (∫ w in q ⁻¹' C, U x w ∂m) = ∫ z in coupledTargetBase ⁻¹' C, x z ∂ρ := by
    refine original_markedIntegral_preserving_originalDenseGrid1143 ρ m
      (originalRadonGridCellSet1143 : T → _) host hNomMeas hHostMeas
      (hπ hC) (hq hC) U hDense hU ?_ x
    intro J
    have hCell := original_sameNominalCell_projectedFullBorel_eq_of_version (F := F) (hY := hY)
      L hq hChannel α hα A J.1 J.2.1 J.2.2 η hSrc (read J.1 J.2.2) (hReadEq J.1 J.2.2)
    have hQuery := congrArg (fun Q : Measure Y => Q C) hCell
    change ((m.restrict (host J)).map q) C =
      ((ρ.restrict (originalRadonGridCellSet1143 J)).map coupledTargetBase) C at hQuery
    rw [Measure.map_apply hq hC, Measure.map_apply hπ hC,
      Measure.restrict_apply (hq hC), Measure.restrict_apply (hπ hC)] at hQuery
    change ρ (originalRadonGridCellSet1143 J ∩ coupledTargetBase ⁻¹' C) = m (host J ∩ q ⁻¹' C)
    rw [Set.inter_comm (originalRadonGridCellSet1143 J) (coupledTargetBase ⁻¹' C),
      Set.inter_comm (host J) (q ⁻¹' C)]
    exact hQuery.symm
  have hTotal (x : Lp ℝ 1 ρ) : (∫ w, U x w ∂m) = ∫ z, x z ∂ρ := by
    simpa only [Set.preimage_univ, Measure.restrict_univ] using
      hMarked Set.univ MeasurableSet.univ x
  exact ⟨U, hMarked, original_sameU_lattice_of_totalMarkedIntegral U hTotal⟩

end ActualSectionSameUCompletion

#print axioms original_physicalSlot_sameNominalU_marked_lattice

end LiteralNominalPhysicalSlot

end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
