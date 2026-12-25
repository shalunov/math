module
public import OptimalDomination
import all OptimalDomination
import all MeasureGeometry

public section

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false

variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]
variable (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X → ℕ} (M : DominationModel P p μ L U N)

include hp hFull M in
theorem DominationModel.fullSingularPair_of_two
    (hN : ∀ᵐ x ∂μ.restrict L, 2 ≤ N x) : ∃ y z, (P y).MutuallySingular (P z) := by
  have hm (j : ℕ) (hj : j < 2) : (M.simplex.row j).map p = μ.restrict L := by
    rw [M.simplex.marginal]
    apply Measure.restrict_congr_set
    have hh := (ae_restrict_iff' M.measurableL).mp hN
    exact hh.mono fun x hx => propext ⟨And.left,fun hx' => ⟨hx',hj.trans_le (hx hx')⟩⟩
  have hsingL : (M.simplex.row 0).MutuallySingular (M.simplex.row 1) := by
    refine ⟨(M.simplex.carrier 0)ᶜ, (M.simplex.measurableCarrier 0).compl,M.simplex.supported 0,?_⟩
    rw [compl_compl]
    exact measure_mono_null (disjoint_left.mp (M.simplex.disjoint (by decide : 0 ≠ 1))) (M.simplex.supported 1)
  have hsingU : (M.diffuseRow 0).MutuallySingular (M.diffuseRow 1) := by
    refine ⟨(M.diffuseCarrier 0)ᶜ,(M.diffuseMeasurable 0).compl,(M.diffuseSpec 0).2,?_⟩
    rw [compl_compl]
    exact measure_mono_null (disjoint_left.mp (M.diffuseDisjoint (by decide : 0 ≠ 1))) (M.diffuseSpec 1).2
  have hpaste (j : ℕ) (hj : j < 2) :
      ∃ y, P y = M.simplex.row j + M.diffuseRow j ∧
        (P y).restrict (p ⁻¹' L) = M.simplex.row j ∧
        (P y).restrict (p ⁻¹' Lᶜ) = M.diffuseRow j :=
    domination_finitePartial_patch P hp μ hFull M.measurableL _ (M.simplex.generated j) (hm j hj) _
      (M.diffuseSpec j).1.1 ((M.diffuseSpec j).1.2.trans M.complements.symm)
  obtain ⟨y,hy,hyL,hyU⟩ := hpaste 0 (by decide)
  obtain ⟨z,hz,hzL,hzU⟩ := hpaste 1 (by decide)
  have hs₀ : (M.simplex.row 0).MutuallySingular (M.diffuseRow 1) := by
    refine ⟨(p ⁻¹' L)ᶜ,(hp M.measurableL).compl,?_⟩
    rw [← hyL,← hzU,preimage_compl]
    simp [Measure.restrict_apply,(hp M.measurableL).compl,hp M.measurableL,inter_comm]
  have hs₁ : (M.diffuseRow 0).MutuallySingular (M.simplex.row 1) := by
    refine ⟨p ⁻¹' L,hp M.measurableL,?_⟩
    rw [← hyU,← hzL,preimage_compl]
    simp [Measure.restrict_apply,(hp M.measurableL).compl,hp M.measurableL,inter_comm]
  refine ⟨y,z,?_⟩
  rw [hy,hz]
  exact (hsingL.add_right hs₀).add_left (hs₁.add_right hsingU)

include hFull in
theorem singularRowsOnCuts_of_rank_two (hP : ∀ y, (P y).map p = μ)
    {R : ℕ → Set X} (hRank : ∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (h₂ : μ (R 2)ᶜ = 0) :
    SingularRowsOnCuts (measurablePullbackBase hp) P := by
  obtain ⟨J,hJ,hJR,K,hK,⟨M⟩⟩ := dominationModel_exists P hp μ hP hFull
  have hh : ∀ᵐ x ∂μ, x ∈ J 2 := by
    have hR : ∀ᵐ x ∂μ, x ∈ R 2 := by rw [ae_iff]; exact h₂
    exact hR.mp (rankLevel_ae_antitone (hRank 2) (hJR 2) le_rfl)
  have hk : ∀ᵐ x ∂μ.restrict (⋃ n, J n \ J (n+1)), 2 ≤ K x := by
    filter_upwards [ae_restrict_mem M.measurableL,ae_restrict_of_ae hh] with x hL hJ₂
    by_contra! hn
    exact (hK x hL).2 (hJ (Nat.succ_le_of_lt hn) hJ₂)
  obtain ⟨y,z,hz⟩ := M.fullSingularPair_of_two hp hFull hk
  exact fun E _ => ⟨y,z,hz.mono Measure.restrict_le_self Measure.restrict_le_self⟩

#print axioms DominationModel.fullSingularPair_of_two
#print axioms singularRowsOnCuts_of_rank_two
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal
noncomputable section
variable {S Ω X Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace X]
set_option linter.unusedSectionVars false

variable {P : Y → Measure S} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {b : BaseSigma S}

theorem massPreservingArrow_transfers_control (E : PositiveBandArrow T P)
    (hrow : ∀ y, E.map (T y) = P y)
    (hMass : ∀ (ν : Measure Ω) [IsFiniteMeasure ν], CountablyGeneratedAC T ν → (E.map ν) univ = ν univ)
    {J : Type*} (G : J → Measure Ω) [∀ j, IsFiniteMeasure (G j)]
    (hG : ∀ j, CountablyGeneratedAC T (G j)) (ν : Measure Ω) [IsFiniteMeasure ν]
    (hν : CountablyGeneratedAC G ν) :
    CountablyGeneratedAC (fun j => E.map (G j)) (E.map ν) := by
  have hm : MarkedPositiveArrowDecoder P T (fun _ : S => (PUnit.unit : PUnit.{1})) (fun _ : Ω => (PUnit.unit : PUnit.{1})) E := by
    refine ⟨hrow,?_⟩
    intro ν hν h
    rw [Measure.map_const,Measure.map_const,hMass ν h]
  exact markedPositiveArrow_transfers_control_on_band measurable_const measurable_const hm G hG ν hν

/-- An arbitrary positive mass-preserving left inverse is already
forced on each recovered base-cut fragment, by two singular fillings. -/
theorem unmarkedPositiveArrow_on_partial_row
    (hF : PastingsClosed b P) (hs : ComplementaryCutSingular b P T)
    (hM : CutMassReadout b P T) (hB : SingularRowsOnCuts b P)
    (E : PositiveBandArrow T P) (hrow : ∀ y, E.map (T y) = P y)
    (hMass : ∀ (ν : Measure Ω) [IsFiniteMeasure ν], CountablyGeneratedAC T ν → (E.map ν) univ = ν univ)
    {A : Set S} (hA : @MeasurableSet S b.sigma A) (y : Y) :
    E.map (partialHostRow P T A y) = (P y).restrict A := by
  have hAm : MeasurableSet A := b.below A hA
  have hAc : @MeasurableSet S b.sigma Aᶜ := hA.compl
  obtain ⟨a,a',ha⟩ := hB Aᶜ hAc
  obtain ⟨z,hz⟩ := hF A hA y a
  obtain ⟨z',hz'⟩ := hF A hA y a'
  have he (j : Y) : ((P y).restrict A + (P j).restrict Aᶜ).restrict A = (P y).restrict A := by
    rw [Measure.restrict_add,Measure.restrict_restrict hAm,Measure.restrict_restrict hAm,
      inter_self,inter_compl_self,Measure.restrict_empty,add_zero]
  have hsame := partialHostRow_same_on hs hA ((congrArg (fun w : Measure S => w.restrict A) hz).trans (he a))
  have hsame' := partialHostRow_same_on hs hA ((congrArg (fun w : Measure S => w.restrict A) hz').trans (he a'))
  have hle (j : Y) : partialHostRow P T A j ≤ T j := finiteBandPart_le _ _
  have hCongr {u v : Measure Ω} [IsFiniteMeasure u] [IsFiniteMeasure v] (h : u = v) :
      E.map u = E.map v := by subst v; rfl
  have hdom : E.map (partialHostRow P T A y) ≤ (P y).restrict A := by
    have hzE := (E.le_map (hle z)).trans_eq (hrow z)
    have hz'E := (E.le_map (hle z')).trans_eq (hrow z')
    rw [hCongr hsame] at hzE
    rw [hCongr hsame'] at hz'E
    exact (le_inf hzE hz'E).trans_eq (by rw [hz,hz',finite_measure_common_inf_of_singular _ _ _ ha])
  let : IsFiniteMeasure (E.map (partialHostRow P T A y)) :=
    ⟨lt_of_le_of_lt (hdom univ) (measure_lt_top _ _)⟩
  refine Measure.eq_of_le_of_measure_univ_eq hdom ?_
  rw [hMass _ ((CountablyGeneratedAC.generator T y).mono (hle y))]
  exact (hM A hA y).trans (Measure.restrict_apply_univ _).symm

#print axioms massPreservingArrow_transfers_control
#print axioms unmarkedPositiveArrow_on_partial_row
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal
noncomputable section
variable {S Ω Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

variable {P : Y → Measure S} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {b : BaseSigma S}

theorem unmarkedPositiveDecoder_unique
    (hF : PastingsClosed b P) (hs : ComplementaryCutSingular b P T)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hM : CutMassReadout b P T) (hB : SingularRowsOnCuts b P)
    {D : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure S} (hD : OriginalEventDecoderSpec b P T D)
    (E : PositiveBandArrow T P) (hrow : ∀ y, E.map (T y) = P y)
    (hMass : ∀ (ν : Measure Ω) [IsFiniteMeasure ν], CountablyGeneratedAC T ν → (E.map ν) univ = ν univ)
    (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν) :
    E.map ν = D ν := by
  have eg (C : Set S) (r : SupportedPartialRow b P C) :
      E.map (eventBandGenerators b P T C r) = (P r.row).restrict r.patch :=
    unmarkedPositiveArrow_on_partial_row hF hs hM hB E hrow hMass r.measurablePatch r.row
  have hFam (C : Set S) : eventBandReadoutFamily b P T C = eventBandGenerators b P T C := by
    funext r
    exact recoveredBandProjection_eq _ _
  let V (C : Set S) := finiteBandPart (eventBandGenerators b P T C) ν
  let instV (C : Set S) : IsFiniteMeasure (V C) := finiteBandPart_isFiniteMeasure _ _
  have hV (C : Set S) : V C ≤ ν := finiteBandPart_le _ _
  have hmV (C : Set S) : CountablyGeneratedAC T (V C) := hν.mono (hV C)
  have hsupp (C : Set S) : (E.map (V C)) Cᶜ = 0 := by
    have hAC := massPreservingArrow_transfers_control E hrow hMass (eventBandGenerators b P T C)
      (fun r => eventBandGenerators_mem_image r) (V C) (finiteBandPart_mem _ _)
    obtain ⟨I,hI,hIac⟩ := hAC
    apply hIac
    let : Countable I := hI.to_subtype
    rw [Measure.sum_apply_of_countable]
    exact ENNReal.tsum_eq_zero.mpr fun r => (congrArg (fun w : Measure S => w Cᶜ) (eg C r.val)).trans r.val.supported
  have hCongr {u v : Measure Ω} [IsFiniteMeasure u] [IsFiniteMeasure v] (h : u = v) :
      E.map u = E.map v := by subst v; rfl
  ext C hC
  have hsum : V C + V Cᶜ = ν := by
    have hd : (V C).MutuallySingular (V Cᶜ) := finiteBandParts_singular _ _
      (fun r s => eventBandGenerators_singular_of_disjoint hF hs hT hM hC disjoint_compl_right r s) _ _
    apply Measure.eq_of_le_of_measure_univ_eq (sum_le_of_measure_singular hd (hV C) (hV Cᶜ))
    have hRead {C : Set S} (hC : MeasurableSet C) : V C univ = (D ν) C := by
      change finiteBandPart (eventBandGenerators b P T C) ν univ = _
      rw [hD.readout ν hC,hFam,recoveredBandProjection_eq]
    rw [Measure.add_apply,hRead hC,hRead hC.compl,measure_add_measure_compl hC,hD.imageMass ν hν]
  have hzero : (E.map (V Cᶜ)) C = 0 := by simpa only [compl_compl] using hsupp Cᶜ
  rw [← hCongr hsum,E.add,Measure.add_apply,hzero,add_zero]
  calc
    _ = (E.map (V C)) univ := by simpa only [hsupp C,add_zero] using
      (measure_add_measure_compl (μ := E.map (V C)) hC)
    _ = V C univ := hMass (V C) (hmV C)
    _ = (D ν) C := by
      rw [hD.readout ν hC,hFam,recoveredBandProjection_eq]

#print axioms unmarkedPositiveDecoder_unique
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
noncomputable section
variable {S Ω Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

variable {P : Y → Measure S} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]

/-- Recover the positive restriction of any positive real-linear signed
band map; off the input band first apply its actual band projection. -/
def signedBandArrowMeasure (F : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P)
    (hF : SignedBandMapPositive F) (ν : Measure Ω) [IsFiniteMeasure ν] : Measure S :=
  let u := finiteBandPart T ν
  let z := (F ⟨u.toSignedMeasure,signed_toSignedMeasure_mem T u (finiteBandPart_mem T ν)⟩).1
  let hz : 0 ≤[univ] z := by
    simpa only [VectorMeasure.restrict_univ] using
      hF ⟨u.toSignedMeasure,signed_toSignedMeasure_mem T u (finiteBandPart_mem T ν)⟩
        (Measure.zero_le_toSignedMeasure u)
  z.toMeasureOfZeroLE univ MeasurableSet.univ hz

instance signedBandArrowMeasure_finite (F : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P)
    (hF : SignedBandMapPositive F) (ν : Measure Ω) [IsFiniteMeasure ν] :
    IsFiniteMeasure (signedBandArrowMeasure F hF ν) :=
  SignedMeasure.toMeasureOfZeroLE_finite _ _ _

theorem signedBandArrowMeasure_signed (F : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P)
    (hF : SignedBandMapPositive F) (ν : Measure Ω) [IsFiniteMeasure ν] :
    (signedBandArrowMeasure F hF ν).toSignedMeasure =
      (F ⟨(finiteBandPart T ν).toSignedMeasure,signed_toSignedMeasure_mem T _ (finiteBandPart_mem _ _)⟩).1 :=
  SignedMeasure.toMeasureOfZeroLE_toSignedMeasure _ _

theorem finiteBandPart_eq_self_of_generated (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν) :
    finiteBandPart T ν = ν := le_antisymm (finiteBandPart_le _ _) (finiteBandPart_greatest _ hν le_rfl)

theorem signedBandArrowMeasure_signed_in_band (F : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P)
    (hF : SignedBandMapPositive F) (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν) :
    (signedBandArrowMeasure F hF ν).toSignedMeasure =
      (F ⟨ν.toSignedMeasure,signed_toSignedMeasure_mem T _ hν⟩).1 := by
  rw [signedBandArrowMeasure_signed]
  exact congrArg (fun a => (F a).1)
    (Subtype.ext (finite_signed_conversion_congr (finiteBandPart_eq_self_of_generated ν hν)))

def signedBandArrow (F : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P)
    (hF : SignedBandMapPositive F) : PositiveBandArrow T P where
  map := signedBandArrowMeasure F hF
  finite ν _ _ := signedBandArrowMeasure_finite _ _ _
  mem ν _ hν := by
    let a := signedBandArrowMeasure F hF ν
    have hTotal : a.toSignedMeasure.totalVariation = a := by
      have he : a.toSignedMeasure = a.toSignedMeasure - (0 : Measure S).toSignedMeasure := by simp
      rw [he, SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
        Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
        Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
      simp
    change CountablyGeneratedAC P a
    rw [← hTotal]
    apply (signedGeneratedBand_mem_iff P _).mp
    rw [signedBandArrowMeasure_signed_in_band F hF ν hν]
    exact (F ⟨ν.toSignedMeasure,signed_toSignedMeasure_mem T _ hν⟩).2
  add μ ν _ _ := by
    apply finite_toSignedMeasure_injective
    rw [Measure.toSignedMeasure_add,signedBandArrowMeasure_signed,signedBandArrowMeasure_signed,
      signedBandArrowMeasure_signed]
    let u : signedGeneratedBand T :=
      ⟨(finiteBandPart T μ).toSignedMeasure,signed_toSignedMeasure_mem T _ (finiteBandPart_mem _ _)⟩
    let v : signedGeneratedBand T :=
      ⟨(finiteBandPart T ν).toSignedMeasure,signed_toSignedMeasure_mem T _ (finiteBandPart_mem _ _)⟩
    have he : (⟨(finiteBandPart T (μ+ν)).toSignedMeasure,
        signed_toSignedMeasure_mem T _ (finiteBandPart_mem _ _)⟩ : signedGeneratedBand T) = u+v := by
      apply Subtype.ext
      change (finiteBandPart T (μ+ν)).toSignedMeasure = u.1+v.1
      exact (finite_signed_conversion_congr (finiteBandPart_add T μ ν)).trans (Measure.toSignedMeasure_add _ _)
    rw [he,map_add]
    rfl
  smul c ν _ := by
    apply finite_toSignedMeasure_injective
    rw [Measure.toSignedMeasure_smul,signedBandArrowMeasure_signed,signedBandArrowMeasure_signed]
    let v : signedGeneratedBand T :=
      ⟨(finiteBandPart T ν).toSignedMeasure,signed_toSignedMeasure_mem T _ (finiteBandPart_mem _ _)⟩
    have he : (⟨(finiteBandPart T (c • ν)).toSignedMeasure,
        signed_toSignedMeasure_mem T _ (finiteBandPart_mem _ _)⟩ : signedGeneratedBand T) = (c : ℝ) • v := by
      apply Subtype.ext
      change (finiteBandPart T (c • ν)).toSignedMeasure = _
      exact (finite_signed_conversion_congr (finiteBandPart_smul_nnreal T ν c)).trans (Measure.toSignedMeasure_smul _ _)
    rw [he,map_smul]
    rfl

theorem bandLinear_ext_on_positive
    {F G : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P}
    (h : ∀ (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν),
      F ⟨ν.toSignedMeasure,signed_toSignedMeasure_mem T _ hν⟩ =
        G ⟨ν.toSignedMeasure,signed_toSignedMeasure_mem T _ hν⟩) :
    F = G := by
  apply LinearMap.ext
  intro s
  let u := s.1.toJordanDecomposition.posPart
  let v := s.1.toJordanDecomposition.negPart
  have hh := (signed_parts_sum T s.1).mp ((signedGeneratedBand_mem_iff T s.1).mp s.2)
  let us : signedGeneratedBand T := ⟨u.toSignedMeasure,signed_toSignedMeasure_mem T _ hh.1⟩
  let vs : signedGeneratedBand T := ⟨v.toSignedMeasure,signed_toSignedMeasure_mem T _ hh.2⟩
  have he : s = us - vs := Subtype.ext (signed_eq_diff_parts s.1)
  change F s = G s
  calc
    F s = F (us - vs) := congrArg F he
    _ = F us - F vs := map_sub F us vs
    _ = G us - G vs := congrArg₂ (· - ·) (h u hh.1) (h v hh.2)
    _ = G (us - vs) := (show G (us - vs) = G us - G vs from map_sub G us vs).symm
    _ = G s := congrArg G he.symm

theorem signedBandArrow_toSignedLinear (F : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P)
    (hF : SignedBandMapPositive F) : (signedBandArrow F hF).toSignedLinear = F := by
  apply bandLinear_ext_on_positive
  intro ν hfin hν
  apply Subtype.ext
  exact ((signedBandArrow F hF).signedVal_positive ν hν).trans
    (signedBandArrowMeasure_signed_in_band F hF ν hν)

#print axioms signedBandArrow
#print axioms signedBandArrow_toSignedLinear
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
noncomputable section
variable {S Ω Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

variable {P : Y → Measure S} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {b : BaseSigma S}

/-- A positive signed-band element is the embedding of a unique
positive physical measure from that band. -/
theorem exists_positive_measure_of_positive_signed {s : signedGeneratedBand T} (hs : 0 ≤ s.1) :
    ∃ (ν : Measure Ω) (_hf : IsFiniteMeasure ν) (hm : CountablyGeneratedAC T ν),
      s = ⟨ν.toSignedMeasure,signed_toSignedMeasure_mem T ν hm⟩ := by
  have hz : 0 ≤[univ] s.1 := by simpa only [VectorMeasure.restrict_univ] using hs
  let ν := s.1.toMeasureOfZeroLE univ MeasurableSet.univ hz
  let hf : IsFiniteMeasure ν := SignedMeasure.toMeasureOfZeroLE_finite _ _ _
  have he : ν.toSignedMeasure = s.1 := SignedMeasure.toMeasureOfZeroLE_toSignedMeasure _ _
  have hν : CountablyGeneratedAC T ν := by
    have hh : ν.toSignedMeasure.totalVariation = ν := by
      have he : ν.toSignedMeasure = ν.toSignedMeasure - (0 : Measure Ω).toSignedMeasure := by simp
      rw [he,SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
        Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
        Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
      simp
    rw [← hh,he]
    exact (signedGeneratedBand_mem_iff T _).mp s.2
  exact ⟨ν,hf,hν,Subtype.ext he.symm⟩

theorem PositiveBandArrow.toSignedLinear_positive (D : PositiveBandArrow T P) :
    SignedBandMapPositive D.toSignedLinear := by
  intro s hs
  obtain ⟨ν,hf,hm,he⟩ := exists_positive_measure_of_positive_signed hs
  let : IsFiniteMeasure (D.map ν) := D.finite ν hm
  rw [he]
  change 0 ≤ D.signedVal ⟨ν.toSignedMeasure,signed_toSignedMeasure_mem T ν hm⟩
  rw [D.signedVal_positive ν hm]
  exact Measure.zero_le_toSignedMeasure _

/-- Exact side conditions on the signed linear map as in the printed
unmarked theorem: positivity, signed mass preservation, left inverse. -/
structure SignedMassLeftInverse (P : Y → Measure S) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
    (F : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P) : Prop where
  positive : SignedBandMapPositive F
  mass : ∀ s : signedGeneratedBand T, (F s).1 univ = s.1 univ
  row : ∀ y, (F ⟨(T y).toSignedMeasure,signed_toSignedMeasure_mem T _ (CountablyGeneratedAC.generator T y)⟩).1 =
    (P y).toSignedMeasure

theorem PositiveBandArrow.toSignedLinear_mass (D : PositiveBandArrow T P)
    (hM : ∀ (ν : Measure Ω) [IsFiniteMeasure ν], CountablyGeneratedAC T ν → (D.map ν) univ = ν univ)
    (s : signedGeneratedBand T) : (D.toSignedLinear s).1 univ = s.1 univ := by
  let u := s.1.toJordanDecomposition.posPart
  let v := s.1.toJordanDecomposition.negPart
  have hh := (signed_parts_sum T s.1).mp ((signedGeneratedBand_mem_iff T s.1).mp s.2)
  let : IsFiniteMeasure (D.map u) := D.finite u hh.1
  let : IsFiniteMeasure (D.map v) := D.finite v hh.2
  have he : s.1 = u.toSignedMeasure - v.toSignedMeasure := signed_eq_diff_parts s.1
  change (D.signedVal s) univ = s.1 univ
  rw [D.signedVal_diff s u v hh.1 hh.2 he]
  conv_rhs => rw [he]
  simp only [PositiveBandArrow.asSigned,sub_apply,Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
    Measure.real,hM u hh.1,hM v hh.2]

theorem signedMassLeftInverse_arrow_row (F : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P)
    (h : SignedMassLeftInverse P T F) (y : Y) : (signedBandArrow F h.positive).map (T y) = P y := by
  change signedBandArrowMeasure F h.positive (T y) = _
  apply finite_toSignedMeasure_injective
  rw [signedBandArrowMeasure_signed_in_band F h.positive _ (CountablyGeneratedAC.generator T y),h.row]

theorem signedMassLeftInverse_arrow_mass (F : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P)
    (h : SignedMassLeftInverse P T F) (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν) :
    ((signedBandArrow F h.positive).map ν) univ = ν univ := by
  change signedBandArrowMeasure F h.positive ν univ = ν univ
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have he := congrArg (fun s : SignedMeasure S => s univ) (signedBandArrowMeasure_signed_in_band F h.positive _ hν)
  rw [h.mass] at he
  simpa only [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,Measure.real] using he

theorem unmarkedSignedDecoder_unique
    (hF : PastingsClosed b P) (hs : ComplementaryCutSingular b P T)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hM : CutMassReadout b P T) (hB : SingularRowsOnCuts b P)
    {D : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure S} (hD : OriginalEventDecoderSpec b P T D)
    {F G : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P}
    (hF' : SignedMassLeftInverse P T F) (hG' : SignedMassLeftInverse P T G) : F = G := by
  rw [← signedBandArrow_toSignedLinear F hF'.positive,← signedBandArrow_toSignedLinear G hG'.positive]
  apply bandLinear_ext_on_positive
  intro ν hfin hν
  let E₁ := signedBandArrow F hF'.positive
  let E₂ := signedBandArrow G hG'.positive
  have h₁ := unmarkedPositiveDecoder_unique hF hs hT hM hB hD E₁
    (signedMassLeftInverse_arrow_row F hF') (signedMassLeftInverse_arrow_mass F hF') ν hν
  have h₂ := unmarkedPositiveDecoder_unique hF hs hT hM hB hD E₂
    (signedMassLeftInverse_arrow_row G hG') (signedMassLeftInverse_arrow_mass G hG') ν hν
  apply Subtype.ext
  change E₁.signedVal _ = E₂.signedVal _
  let : IsFiniteMeasure (E₁.map ν) := E₁.finite ν hν
  let : IsFiniteMeasure (E₂.map ν) := E₂.finite ν hν
  rw [E₁.signedVal_positive ν hν,E₂.signedVal_positive ν hν]
  exact finite_signed_conversion_congr (h₁.trans h₂.symm)

#print axioms unmarkedSignedDecoder_unique
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
noncomputable section
universe us uo ux uy ui uk
variable {S : Type us} {Ω : Type uo} {X : Type ux} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000
variable (P : Y → Measure S) (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]

theorem originalEventDecoder_function_unique
    {D₁ D₂ : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure S}
    (h₁ : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D₁)
    (h₂ : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D₂) :
    D₁ = D₂ := by
  funext v hf
  ext C hC
  exact (h₁.readout v hC).trans (h₂.readout v hC).symm

/-- The unmarked case of 11.3.1, with one fixed decoder and the actual
intrinsic host base cuts. Any prescribed disjoint partial rows can be
used in the signed linear lattice section. -/
theorem metricDecodingUnmarked [Nonempty Y]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ → Set X} (hRank : ∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (h₂ : μ (R 2)ᶜ = 0)
    (hMass : ∀ y, T y univ = P y univ)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z)) :
    ∃ (D : PositiveBandArrow T P) (A : PartialRowRepresentation P T p)
      (E : Measure S → Measure Ω),
      OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map ∧
      (∀ j y, A.out j y = partialHostRow P T (p ⁻¹' j.1) y) ∧
      CompleteSourceBandCorrespondence.{us,uo,ux,uy,ui,uk} A D ∧
      SignedMassLeftInverse P T D.toSignedLinear ∧
      (∀ L, SignedMassLeftInverse P T L → L = D.toSignedLinear) ∧
      NonlinearMeasureSolidExtensionSpec P p hp μ T D.map D.toSignedLinear E ∧
      ∀ S₀ : Set (SupportedPartialRow (measurablePullbackBase hp) P univ),
        (∀ r ∈ S₀, sourcePartial (measurablePullbackBase hp) P r ≠ 0) →
        S₀.Pairwise (Function.onFun Measure.MutuallySingular (sourcePartial (measurablePullbackBase hp) P)) →
        ∃ (I : (ν : Measure S) → [IsFiniteMeasure ν] → Measure Ω)
          (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
          (hI : OriginalPositiveSectionSpec (measurablePullbackBase hp) P T S₀ D.map I)
          (SI : signedGeneratedBand P →ₗ[ℝ] signedGeneratedBand T),
          OriginalSignedSectionSpec hD hI D.toSignedLinear SI := by
  have hS := singularRowsOnCuts_of_rank_two hp hFull hP hRank h₂
  let hF := generatedComplete_implies_paste P hp μ hP hFull
  let hAC := hFull.acComplete hp
  let hs := complementaryCutSingular_of_isometry hF T hT
  let hm := cutMassReadout_of_branching_isometry hF T hT hMass
    (measurablePullbackBase_common_marginal hp μ hP) hS
  let A := unmarkedPartialRowRepresentation hp hF hs hT hm
  obtain ⟨D,hD,hCorr⟩ := original_abstract_source_band_correspondence_unmarked
    (P := P) (T := T) hp μ hP hAC hF hS hT hMass
  have hSigned : SignedMassLeftInverse P T D.toSignedLinear := by
    refine ⟨D.toSignedLinear_positive,D.toSignedLinear_mass hD.imageMass,?_⟩
    intro y
    let hGen := CountablyGeneratedAC.generator T y
    let : IsFiniteMeasure (D.map (T y)) := D.finite _ hGen
    exact (D.signedVal_positive (T y) hGen).trans (finite_signed_conversion_congr (hD.recover y))
  have hUnique : ∀ L, SignedMassLeftInverse P T L → L = D.toSignedLinear :=
    fun L hL => unmarkedSignedDecoder_unique hF hs hT hm hS hD hL hSigned
  obtain ⟨D₀,S₁,E,hD₀,hE⟩ := original_nonlinear_solid_extension_of_branching_isometry
    P hp μ hP hFull hF hS T hT hMass
  have he := originalEventDecoder_function_unique P T hp hD₀ hD
  subst D₀
  have hE' : NonlinearMeasureSolidExtensionSpec P p hp μ T D.map D.toSignedLinear E := by
    refine ⟨hE.finite,hE.image,hE.recover,hE.row,hE.partialRow,hE.twoMeet,hE.countFiniteMeet,
      hE.mass,hE.inf,hE.sup,hE.distance,?_,hE.uniqueByTwoMeets⟩
    intro u v _ _ hu hv
    let : IsFiniteMeasure (E u) := hE.finite u hu
    let : IsFiniteMeasure (E v) := hE.finite v hv
    let : IsFiniteMeasure (D.map (E u)) := D.finite _ (hE.image u hu)
    let : IsFiniteMeasure (D.map (E v)) := D.finite _ (hE.image v hv)
    let a : signedGeneratedBand T := ⟨(E u).toSignedMeasure,signed_toSignedMeasure_mem T _ (hE.image u hu)⟩
    let b : signedGeneratedBand T := ⟨(E v).toSignedMeasure,signed_toSignedMeasure_mem T _ (hE.image v hv)⟩
    change (D.toSignedLinear (a-b)).1 = _
    have hh : D.toSignedLinear (a-b) = D.toSignedLinear a - D.toSignedLinear b :=
      map_sub D.toSignedLinear a b
    refine (congrArg Subtype.val hh).trans ?_
    change D.signedVal a - D.signedVal b = _
    exact congrArg₂ (· - ·)
      ((D.signedVal_positive _ (hE.image u hu)).trans (finite_signed_conversion_congr (hE.recover u hu)))
      ((D.signedVal_positive _ (hE.image v hv)).trans (finite_signed_conversion_congr (hE.recover v hv)))
  refine ⟨D,A,E,hD,fun j y => rfl,hCorr,hSigned,hUnique,hE',?_⟩
  intro S₀ hn₀ hs₀
  obtain ⟨I,hI⟩ := original_positive_section_given_decoder
    P hp μ hP hAC hF hS T hT hMass S₀ hn₀ hs₀ hD
  obtain ⟨SD,SI,hSI⟩ := originalSignedSection_of_positive hD hI
  have hSD : SD = D.toSignedLinear := by
    apply bandLinear_ext_on_positive
    intro ν _ hν
    apply Subtype.ext
    exact (hSI.decoderPositive ν hν).trans (D.signedVal_positive ν hν).symm
  exact ⟨I,hD,hI,SI,hSD ▸ hSI⟩

#print axioms metricDecodingUnmarked
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
noncomputable section
universe ux uo ub uy ui uk
variable {S : Type ux} {Ω : Type uo} {X : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
variable {P : Y → Measure S} {T : Y → Measure Ω}
variable [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : S → X} {q : Ω → X}

def sourceEventFamily (P : Y → Measure S) (C : Set S) (y : Y) : Measure S :=
  (P y).restrict C

instance sourceEventFamily_finite (C : Set S) (y : Y) :
    IsFiniteMeasure (sourceEventFamily P C y) := inferInstanceAs (IsFiniteMeasure ((P y).restrict C))

theorem sourceEventFamily_projection {ν : Measure S} [IsFiniteMeasure ν] (hν : CountablyGeneratedAC P ν)
    {C : Set S} (hC : MeasurableSet C) : finiteBandPart (sourceEventFamily P C) ν = ν.restrict C := by
  have hl : ν.restrict C ≤ finiteBandPart (sourceEventFamily P C) ν := by
    obtain ⟨J,hJ,hh⟩ := hν
    apply finiteBandPart_greatest _ _ Measure.restrict_le_self
    refine ⟨J,hJ,?_⟩
    change ν.restrict C ≪ Measure.sum (fun j : J => (P j.1).restrict C)
    rw [← Measure.restrict_sum _ hC]
    exact hh.restrict C
  apply le_antisymm _ hl
  let θ := finiteBandPart (sourceEventFamily P C) ν
  obtain ⟨J,hJ,hh⟩ := finiteBandPart_mem (sourceEventFamily P C) ν
  have hNull : θ Cᶜ = 0 := by
    apply hh
    rw [Measure.sum_apply _ hC.compl]
    exact ENNReal.tsum_eq_zero.mpr fun j => by simp [sourceEventFamily,Measure.restrict_apply hC.compl]
  have he : θ.restrict C = θ :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hNull)
  change θ ≤ ν.restrict C
  rw [← he]
  exact Measure.restrict_mono (s := C) Subset.rfl (finiteBandPart_le _ _)

/-- Event projection interface for the RN section. The host carriers
are relative to a test law; nothing asserts a simultaneous spatial map. -/
structure ExactProjectionReadout {K : Set S → Type ui} (G : (C : Set S) → K C → Measure Ω)
    [∀ C i, IsFiniteMeasure (G C i)] (D : PositiveBandArrow T P) : Prop where
  readout : ∀ (ν : Measure Ω) [IsFiniteMeasure ν] {C : Set S}, MeasurableSet C →
    (D.map ν) C = (finiteBandPart (G C) ν) univ
  restrict : ∀ (ν : Measure Ω) [IsFiniteMeasure ν] {C : Set S}, MeasurableSet C →
    D.map (finiteBandPart (G C) ν) = (D.map ν).restrict C
  finite : ∀ (ν : Measure Ω) [IsFiniteMeasure ν], IsFiniteMeasure (D.map ν)
  imageMass : ∀ (ν : Measure Ω) [IsFiniteMeasure ν], CountablyGeneratedAC T ν → (D.map ν) univ = ν univ

theorem marked_projection_readout (hp : Measurable p) (hq : Measurable q)
    {A : PartialRowRepresentation P T p} (D : MarkedBandPositiveDecoder P T p q)
    (h : CompleteSourceBandCorrespondence.{ux,uo,ub,uy,uy,uk} A D.toArrow) :
    ExactProjectionReadout (fun C => partialRowBandImage A (sourceEventFamily P C)) D.toArrow := by
  let V (C : Set S) := partialRowBandImage A (sourceEventFamily P C)
  have hFin (ν : Measure Ω) [IsFiniteMeasure ν] : IsFiniteMeasure (D.toArrow.map ν) := by
    change IsFiniteMeasure (D.map (finiteBandPart T ν) (finiteBandPart_mem T ν))
    exact D.finite _ _
  have hm := D.toArrow_is_marked.mass hp hq
  have hCongr {u v : Measure Ω} [IsFiniteMeasure u] [IsFiniteMeasure v] (he : u = v) :
      D.toArrow.map u = D.toArrow.map v := by subst v; rfl
  have hRestr (ν : Measure Ω) [IsFiniteMeasure ν] {C : Set S} (hC : MeasurableSet C) :
      D.toArrow.map (finiteBandPart (V C) ν) = (D.toArrow.map ν).restrict C := by
    let u := finiteBandPart T ν
    have hu : CountablyGeneratedAC T u := finiteBandPart_mem T ν
    have huEq : D.toArrow.map u = D.toArrow.map ν := D.toArrow_agrees u hu
    have hF : finiteBandPart (V C) u = finiteBandPart (V C) ν :=
      finiteBandPart_comp_of_subset _ _ (partialRowBandImage_mem A _) ν
    exact (hCongr hF.symm).trans ((h.intertwine (sourceEventFamily P C) u hu).trans
      ((sourceEventFamily_projection (D.toArrow.mem u hu) hC).trans
        (congrArg (fun a : Measure S => a.restrict C) huEq)))
  refine ⟨?_,hRestr,hFin,hm⟩
  intro ν _ C hC
  have hGen : CountablyGeneratedAC T (finiteBandPart (V C) ν) :=
    (finiteBandPart_mem _ _).of_generators (partialRowBandImage_mem A _)
  have he := congrArg (fun a : Measure S => a univ) (hRestr ν hC)
  exact ((Measure.restrict_apply_univ C).symm.trans he.symm).trans (hm _ hGen)

#print axioms sourceEventFamily_projection
#print axioms marked_projection_readout
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
noncomputable section
universe t
variable {X Ω Y I : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {P : Y → Measure X} {T : Y → Measure Ω}
variable {W : PositiveBandArrow T P}
variable {K : Set X → Type t} {Kf : (C : Set X) → K C → Measure Ω}
variable [∀ C i, IsFiniteMeasure (Kf C i)]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

def readoutCarrier (Kf : (C : Set X) → K C → Measure Ω) [∀ C i, IsFiniteMeasure (Kf C i)]
    (θ : Measure Ω) [IsFiniteMeasure θ] (C : Set X) : Set Ω := bandCarrier (Kf C) θ

theorem readoutCarrier_measurable (θ : Measure Ω) [IsFiniteMeasure θ] (C : Set X) :
    MeasurableSet (readoutCarrier Kf θ C) := bandCarrier_measurable _ _

theorem readoutCarrier_projection {θ ν : Measure Ω} [IsFiniteMeasure θ] [IsFiniteMeasure ν]
    (hν : ν ≪ θ) (C : Set X) : finiteBandPart (Kf C) ν = ν.restrict (readoutCarrier Kf θ C) :=
  finiteBandPart_eq_restrict_of_ac _ hν

theorem readout_originalDecoder_apply_principal (hD : ExactProjectionReadout Kf W)
    {θ ν : Measure Ω} [IsFiniteMeasure θ] [IsFiniteMeasure ν] (hν : ν ≪ θ)
    {C : Set X} (hC : MeasurableSet C) :
    W.map ν C = ν (readoutCarrier Kf θ C) := by
  rw [hD.readout ν hC,readoutCarrier_projection hν,Measure.restrict_apply_univ]

theorem readout_originalDecoder_on_restriction_disjoint_union (hD : ExactProjectionReadout Kf W)
    (θ : Measure Ω) [IsFiniteMeasure θ] {E : ℕ → Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) (hd : Pairwise (Function.onFun Disjoint E)) :
    W.map (θ.restrict (⋃ n, E n)) = Measure.sum (fun n => W.map (θ.restrict (E n))) := by
  ext C hC
  let H := readoutCarrier Kf θ C
  have hH : MeasurableSet H := readoutCarrier_measurable (Kf := Kf) θ C
  have hleft : W.map (θ.restrict (⋃ n, E n)) C = (θ.restrict (⋃ n, E n)) H :=
    readout_originalDecoder_apply_principal hD
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) hC
  have hright (n : ℕ) : W.map (θ.restrict (E n)) C = (θ.restrict (E n)) H :=
    readout_originalDecoder_apply_principal hD
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) hC
  rw [hleft, Measure.restrict_iUnion hd hE, Measure.sum_apply _ hH, Measure.sum_apply _ hC]
  exact tsum_congr (fun n => (hright n).symm)

theorem readout_originalDecoder_zero (hD : ExactProjectionReadout Kf W) : W.map (0 : Measure Ω) = 0 := by
  ext C hC
  rw [readout_originalDecoder_apply_principal hD (Measure.AbsolutelyContinuous.refl _) hC]
  rfl

theorem readout_originalDecoder_isFiniteMeasure (hD : ExactProjectionReadout Kf W)
    (θ : Measure Ω) [IsFiniteMeasure θ] : IsFiniteMeasure (W.map θ) := by
  refine ⟨?_⟩
  rw [readout_originalDecoder_apply_principal hD (Measure.AbsolutelyContinuous.refl _) MeasurableSet.univ]
  exact measure_lt_top _ _


noncomputable def readout_principalDensitySection (hD : ExactProjectionReadout Kf W)
    (θ : Measure Ω) [IsFiniteMeasure θ] (f : X → ℝ≥0∞) : Measure Ω :=
  Measure.ofMeasurable (fun H _ => ∫⁻ x, f x ∂(W.map (θ.restrict H)))
    (by rw [finiteDecoder_congr (D := W.map) _ _ (Measure.restrict_empty (μ := θ)), readout_originalDecoder_zero hD, lintegral_zero_measure])
    (by
      intro E hE hd
      rw [readout_originalDecoder_on_restriction_disjoint_union hD θ hE hd, lintegral_sum_measure])

theorem readout_principalDensitySection_apply (hD : ExactProjectionReadout Kf W)
    (θ : Measure Ω) [IsFiniteMeasure θ] (f : X → ℝ≥0∞) {H : Set Ω} (hH : MeasurableSet H) :
    readout_principalDensitySection hD θ f H = ∫⁻ x, f x ∂(W.map (θ.restrict H)) :=
  Measure.ofMeasurable_apply _ hH

theorem readout_principalDensitySection_absoluteContinuous (hD : ExactProjectionReadout Kf W)
    (θ : Measure Ω) [IsFiniteMeasure θ] (f : X → ℝ≥0∞) : readout_principalDensitySection hD θ f ≪ θ := by
  apply Measure.AbsolutelyContinuous.mk
  intro H hH h0
  rw [readout_principalDensitySection_apply hD θ f hH,
    finiteDecoder_congr (D := W.map) _ _ (Measure.restrict_eq_zero.mpr h0),
    readout_originalDecoder_zero hD, lintegral_zero_measure]

theorem readout_principalDensitySection_mass (hD : ExactProjectionReadout Kf W)
    (θ : Measure Ω) [IsFiniteMeasure θ] (f : X → ℝ≥0∞) :
    readout_principalDensitySection hD θ f univ = (W.map θ).withDensity f univ := by
  rw [readout_principalDensitySection_apply hD θ f MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
    finiteDecoder_congr (D := W.map) _ _ (Measure.restrict_univ (μ := θ)), Measure.restrict_univ]

theorem readout_principalDensitySection_finite (hD : ExactProjectionReadout Kf W)
    (θ : Measure Ω) [IsFiniteMeasure θ] (f : X → ℝ≥0∞) [IsFiniteMeasure ((W.map θ).withDensity f)] :
    IsFiniteMeasure (readout_principalDensitySection hD θ f) :=
  ⟨(readout_principalDensitySection_mass hD θ f).trans_lt (measure_lt_top _ _)⟩

theorem readout_principalDensitySection_recovers (hD : ExactProjectionReadout Kf W)
    (θ : Measure Ω) [IsFiniteMeasure θ] (f : X → ℝ≥0∞) [IsFiniteMeasure ((W.map θ).withDensity f)] :
    letI := readout_principalDensitySection_finite hD θ f
    W.map (readout_principalDensitySection hD θ f) = (W.map θ).withDensity f := by
  let := readout_principalDensitySection_finite hD θ f
  ext C hC
  rw [readout_originalDecoder_apply_principal hD (readout_principalDensitySection_absoluteContinuous hD θ f) hC,
    readout_principalDensitySection_apply hD θ f (readoutCarrier_measurable (Kf := Kf) θ C), withDensity_apply _ hC]
  rw [finiteDecoder_congr (D := W.map) _ _ (readoutCarrier_projection (Kf := Kf) (Measure.AbsolutelyContinuous.refl θ) C).symm,
    hD.restrict θ hC]


theorem readout_originalDecoder_mono (hD : ExactProjectionReadout Kf W)
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≤ ν) : W.map μ ≤ W.map ν := by
  apply Measure.le_iff.mpr
  intro C hC
  rw [readout_originalDecoder_apply_principal hD h.absolutelyContinuous hC,
    readout_originalDecoder_apply_principal hD (Measure.AbsolutelyContinuous.refl ν) hC]
  exact h _

theorem readout_principalDensitySection_congr_ae (hD : ExactProjectionReadout Kf W)
    (θ : Measure Ω) [IsFiniteMeasure θ] {f g : X → ℝ≥0∞} (h : f =ᵐ[W.map θ] g) :
    readout_principalDensitySection hD θ f = readout_principalDensitySection hD θ g := by
  ext H hH
  rw [readout_principalDensitySection_apply hD θ f hH, readout_principalDensitySection_apply hD θ g hH]
  exact lintegral_congr_ae
    ((readout_originalDecoder_mono hD (Measure.restrict_le_self (s := H))).absolutelyContinuous.ae_eq h)

theorem readout_principalDensitySection_add (hD : ExactProjectionReadout Kf W)
    (θ : Measure Ω) [IsFiniteMeasure θ] {f g : X → ℝ≥0∞} (hf : Measurable f) :
    readout_principalDensitySection hD θ (f + g) =
      readout_principalDensitySection hD θ f + readout_principalDensitySection hD θ g := by
  ext H hH
  simp only [Measure.add_apply, readout_principalDensitySection_apply hD θ _ hH, Pi.add_apply]
  exact lintegral_add_left hf g

theorem readout_principalDensitySection_smul (hD : ExactProjectionReadout Kf W)
    (θ : Measure Ω) [IsFiniteMeasure θ] (c : ℝ≥0) (f : X → ℝ≥0∞) :
    readout_principalDensitySection hD θ (c • f) = c • readout_principalDensitySection hD θ f := by
  ext H hH
  simp only [Measure.smul_apply, readout_principalDensitySection_apply hD θ _ hH,
    Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact lintegral_const_mul' c f ENNReal.coe_ne_top

/-- The actual section on the principal source cone of the decoded row.
Its value outside that cone is not part of the specification. -/
noncomputable def readout_principalRNSection (hD : ExactProjectionReadout Kf W)
    (θ : Measure Ω) [IsFiniteMeasure θ] (ν : Measure X) : Measure Ω :=
  readout_principalDensitySection hD θ (ν.rnDeriv (W.map θ))

theorem readout_principalRNSection_AC (hD : ExactProjectionReadout Kf W)
    (θ : Measure Ω) [IsFiniteMeasure θ] (ν : Measure X) : readout_principalRNSection hD θ ν ≪ θ :=
  readout_principalDensitySection_absoluteContinuous hD θ _

theorem readout_principalRNSection_finite (hD : ExactProjectionReadout Kf W)
    {θ : Measure Ω} [IsFiniteMeasure θ] {ν : Measure X} [IsFiniteMeasure ν] (hν : ν ≪ W.map θ) :
    IsFiniteMeasure (readout_principalRNSection hD θ ν) := by
  let := readout_originalDecoder_isFiniteMeasure hD θ
  have hw : IsFiniteMeasure ((W.map θ).withDensity (ν.rnDeriv (W.map θ))) := by
    rw [Measure.withDensity_rnDeriv_eq _ _ hν]
    infer_instance
  exact readout_principalDensitySection_finite hD θ _

theorem readout_principalRNSection_mass (hD : ExactProjectionReadout Kf W)
    {θ : Measure Ω} [IsFiniteMeasure θ] {ν : Measure X} [IsFiniteMeasure ν] (hν : ν ≪ W.map θ) :
    readout_principalRNSection hD θ ν univ = ν univ := by
  let := readout_originalDecoder_isFiniteMeasure hD θ
  exact (readout_principalDensitySection_mass hD θ _).trans
    (congrArg (fun μ : Measure X => μ univ) (Measure.withDensity_rnDeriv_eq _ _ hν))

theorem readout_principalRNSection_recovers (hD : ExactProjectionReadout Kf W)
    {θ : Measure Ω} [IsFiniteMeasure θ] {ν : Measure X} [IsFiniteMeasure ν] (hν : ν ≪ W.map θ) :
    letI := readout_principalRNSection_finite hD hν
    W.map (readout_principalRNSection hD θ ν) = ν := by
  let := readout_originalDecoder_isFiniteMeasure hD θ
  have hw : IsFiniteMeasure ((W.map θ).withDensity (ν.rnDeriv (W.map θ))) := by
    rw [Measure.withDensity_rnDeriv_eq _ _ hν]
    infer_instance
  exact (readout_principalDensitySection_recovers hD θ _).trans (Measure.withDensity_rnDeriv_eq _ _ hν)

theorem readout_principalRNSection_add (hD : ExactProjectionReadout Kf W)
    (θ : Measure Ω) [IsFiniteMeasure θ] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    readout_principalRNSection hD θ (μ + ν) = readout_principalRNSection hD θ μ + readout_principalRNSection hD θ ν := by
  let := readout_originalDecoder_isFiniteMeasure hD θ
  exact (readout_principalDensitySection_congr_ae hD θ (Measure.rnDeriv_add μ ν (W.map θ))).trans
    (readout_principalDensitySection_add hD θ (μ.measurable_rnDeriv (W.map θ)))

theorem readout_principalRNSection_smul (hD : ExactProjectionReadout Kf W)
    (θ : Measure Ω) [IsFiniteMeasure θ] (c : ℝ≥0) (μ : Measure X) [IsFiniteMeasure μ] :
    readout_principalRNSection hD θ (c • μ) = c • readout_principalRNSection hD θ μ := by
  let := readout_originalDecoder_isFiniteMeasure hD θ
  exact (readout_principalDensitySection_congr_ae hD θ (Measure.rnDeriv_smul_left μ (W.map θ) c)).trans
    (readout_principalDensitySection_smul hD θ c _)


theorem readout_principalRNSection_indicator (hD : ExactProjectionReadout Kf W)
    (θ : Measure Ω) [IsFiniteMeasure θ] {C : Set X} (hC : MeasurableSet C) :
    readout_principalRNSection hD θ ((W.map θ).restrict C) =
      finiteBandPart (Kf C) θ := by
  let := readout_originalDecoder_isFiniteMeasure hD θ
  have hf : Measurable (C.indicator (1 : X → ℝ≥0∞)) := measurable_const.indicator hC
  have hrn := Measure.rnDeriv_withDensity (W.map θ) hf
  rw [withDensity_indicator_one hC] at hrn
  calc
    _ = readout_principalDensitySection hD θ (C.indicator (1 : X → ℝ≥0∞)) :=
      readout_principalDensitySection_congr_ae hD θ hrn
    _ = _ := by
      ext H hH
      rw [readout_principalDensitySection_apply hD θ _ hH, lintegral_indicator_one hC,
        readout_originalDecoder_apply_principal hD
          (Measure.absolutelyContinuous_of_le (Measure.restrict_le_self (s := H) : θ.restrict H ≤ θ)) hC,
        readoutCarrier_projection (Kf := Kf) (Measure.AbsolutelyContinuous.refl θ) C,
        Measure.restrict_apply (readoutCarrier_measurable (Kf := Kf) θ C), Measure.restrict_apply hH]
      rw [inter_comm]

theorem readout_originalDecoder_sum (hD : ExactProjectionReadout Kf W)
    (μ : I → Measure Ω) [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure (Measure.sum μ)] :
    W.map (Measure.sum μ) = Measure.sum (fun i => W.map (μ i)) := by
  ext C hC
  let ξ := Measure.sum μ
  let H := readoutCarrier Kf ξ C
  have hH : MeasurableSet H := readoutCarrier_measurable (Kf := Kf) ξ C
  have hleft : W.map ξ C = ξ H := readout_originalDecoder_apply_principal hD
    (Measure.AbsolutelyContinuous.refl ξ) hC
  have hright (i : I) : W.map (μ i) C = μ i H :=
    readout_originalDecoder_apply_principal hD (Measure.le_sum μ i).absolutelyContinuous hC
  change W.map ξ C = _
  rw [hleft, Measure.sum_apply _ hC]
  exact (Measure.sum_apply μ hH).trans (tsum_congr (fun _ => (hright _).symm))


noncomputable def readout_decodedPrincipalRows (_hD : ExactProjectionReadout Kf W)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)] (i : I) : Measure X :=
  W.map (θ i)

instance readout_decodedPrincipalRows_isFinite (hD : ExactProjectionReadout Kf W)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)] (i : I) :
    IsFiniteMeasure (readout_decodedPrincipalRows hD θ i) := readout_originalDecoder_isFiniteMeasure hD (θ i)

/-- Assemble the local sections along disjoint decoded principal rows.
The actual output is countably supported in the family for each input;
no countability or common carrier is required of the full family. -/
noncomputable def readout_disjointRNSection (hD : ExactProjectionReadout Kf W)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)] (ν : Measure X) [IsFiniteMeasure ν] : Measure Ω :=
  Measure.sum (fun i => readout_principalRNSection hD (θ i) (principalRowPiece (readout_decodedPrincipalRows hD θ) ν i))

theorem readout_disjointRNSection_mass (hD : ExactProjectionReadout Kf W)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)]
    (hdis : Pairwise (Function.onFun Measure.MutuallySingular (readout_decodedPrincipalRows hD θ)))
    (ν : Measure X) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC (readout_decodedPrincipalRows hD θ) ν) :
    readout_disjointRNSection hD θ ν univ = ν univ := by
  rw [readout_disjointRNSection, Measure.sum_apply _ MeasurableSet.univ]
  have he := congrArg (fun σ : Measure X => σ univ) (principalRowPieces_sum _ hdis ν hν)
  rw [Measure.sum_apply _ MeasurableSet.univ] at he
  refine (tsum_congr (fun i => readout_principalRNSection_mass hD ?_)).trans he
  exact principalRowPiece_AC (readout_decodedPrincipalRows hD θ) ν i

theorem readout_disjointRNSection_finite (hD : ExactProjectionReadout Kf W)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)]
    (hdis : Pairwise (Function.onFun Measure.MutuallySingular (readout_decodedPrincipalRows hD θ)))
    (ν : Measure X) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC (readout_decodedPrincipalRows hD θ) ν) :
    IsFiniteMeasure (readout_disjointRNSection hD θ ν) :=
  ⟨(readout_disjointRNSection_mass hD θ hdis ν hν).trans_lt (measure_lt_top _ _)⟩

theorem readout_disjointRNSection_mem_image (hD : ExactProjectionReadout Kf W)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)] (hθ : ∀ i, CountablyGeneratedAC T (θ i))
    (hdis : Pairwise (Function.onFun Measure.MutuallySingular (readout_decodedPrincipalRows hD θ)))
    (ν : Measure X) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC (readout_decodedPrincipalRows hD θ) ν) :
    CountablyGeneratedAC T (readout_disjointRNSection hD θ ν) := by
  let : IsFiniteMeasure (Measure.sum (fun i => readout_principalRNSection hD (θ i)
      (principalRowPiece (readout_decodedPrincipalRows hD θ) ν i))) := readout_disjointRNSection_finite hD θ hdis ν hν
  apply CountablyGeneratedAC.sum_of_finite
  intro i
  exact (hθ i).trans_ac (readout_principalRNSection_AC hD (θ i) _)

theorem readout_disjointRNSection_recovers (hD : ExactProjectionReadout Kf W)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)]
    (hdis : Pairwise (Function.onFun Measure.MutuallySingular (readout_decodedPrincipalRows hD θ)))
    (ν : Measure X) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC (readout_decodedPrincipalRows hD θ) ν) :
    letI := readout_disjointRNSection_finite hD θ hdis ν hν
    W.map (readout_disjointRNSection hD θ ν) = ν := by
  let := readout_disjointRNSection_finite hD θ hdis ν hν
  let r := readout_decodedPrincipalRows hD θ
  let μ (i : I) := readout_principalRNSection hD (θ i) (principalRowPiece r ν i)
  let : ∀ i, IsFiniteMeasure (μ i) := fun i =>
    readout_principalRNSection_finite hD (principalRowPiece_AC r ν i)
  let : IsFiniteMeasure (Measure.sum μ) := readout_disjointRNSection_finite hD θ hdis ν hν
  change W.map (Measure.sum μ) = ν
  calc
    _ = Measure.sum (fun i => W.map (μ i)) := readout_originalDecoder_sum hD μ
    _ = Measure.sum (principalRowPiece r ν) := congrArg Measure.sum
      (funext (fun i => readout_principalRNSection_recovers hD (principalRowPiece_AC r ν i)))
    _ = _ := principalRowPieces_sum r hdis ν hν


theorem readout_disjointRNSection_add (hD : ExactProjectionReadout Kf W)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    readout_disjointRNSection hD θ (μ + ν) = readout_disjointRNSection hD θ μ + readout_disjointRNSection hD θ ν := by
  let r := readout_decodedPrincipalRows hD θ
  have he (i : I) : principalRowPiece r (μ + ν) i = principalRowPiece r μ i + principalRowPiece r ν i :=
    finiteBandPart_add _ _ _
  ext C hC
  simp only [readout_disjointRNSection, Measure.add_apply, Measure.sum_apply _ hC]
  have hpoint (i : I) :
      readout_principalRNSection hD (θ i) (principalRowPiece r (μ + ν) i) C =
        readout_principalRNSection hD (θ i) (principalRowPiece r μ i) C +
          readout_principalRNSection hD (θ i) (principalRowPiece r ν i) C := by
    rw [he i, readout_principalRNSection_add, Measure.add_apply]
  exact (tsum_congr hpoint).trans ENNReal.tsum_add

theorem readout_disjointRNSection_smul (hD : ExactProjectionReadout Kf W)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)] (c : ℝ≥0)
    (μ : Measure X) [IsFiniteMeasure μ] :
    readout_disjointRNSection hD θ (c • μ) = c • readout_disjointRNSection hD θ μ := by
  let r := readout_decodedPrincipalRows hD θ
  have he (i : I) : principalRowPiece r (c • μ) i = c • principalRowPiece r μ i :=
    finiteBandPart_smul_nnreal _ _ _
  ext C hC
  simp only [readout_disjointRNSection, Measure.smul_apply, Measure.sum_apply _ hC, ENNReal.smul_def, smul_eq_mul]
  have hpoint (i : I) : readout_principalRNSection hD (θ i) (principalRowPiece r (c • μ) i) C =
      ↑c * readout_principalRNSection hD (θ i) (principalRowPiece r μ i) C := by
    rw [he i, readout_principalRNSection_smul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact (tsum_congr hpoint).trans ENNReal.tsum_mul_left

theorem readout_disjointRNSection_mono (hD : ExactProjectionReadout Kf W)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hle : μ ≤ ν) :
    readout_disjointRNSection hD θ μ ≤ readout_disjointRNSection hD θ ν := by
  have he := readout_disjointRNSection_add hD θ (ν - μ) μ
  have hc (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : μ = ν) :
      readout_disjointRNSection hD θ μ = readout_disjointRNSection hD θ ν := by subst ν; rfl
  exact ((Measure.le_add_left le_rfl).trans_eq he.symm).trans_eq
    (hc _ _ (Measure.sub_add_cancel_of_le hle))

theorem readout_disjointRNSection_inf (hD : ExactProjectionReadout Kf W)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)] (hθ : ∀ i, CountablyGeneratedAC T (θ i))
    (hdis : Pairwise (Function.onFun Measure.MutuallySingular (readout_decodedPrincipalRows hD θ)))
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : CountablyGeneratedAC (readout_decodedPrincipalRows hD θ) μ)
    (hν : CountablyGeneratedAC (readout_decodedPrincipalRows hD θ) ν) :
    letI : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
    readout_disjointRNSection hD θ (μ ⊓ ν) = readout_disjointRNSection hD θ μ ⊓ readout_disjointRNSection hD θ ν := by
  let J (ξ : Measure X) [IsFiniteMeasure ξ] := readout_disjointRNSection hD θ ξ
  let : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have hμν : CountablyGeneratedAC (readout_decodedPrincipalRows hD θ) (μ ⊓ ν) := hμ.mono inf_le_left
  let : IsFiniteMeasure (J (μ ⊓ ν)) := readout_disjointRNSection_finite hD θ hdis _ hμν
  let : IsFiniteMeasure (J μ) := readout_disjointRNSection_finite hD θ hdis _ hμ
  let : IsFiniteMeasure (J ν) := readout_disjointRNSection_finite hD θ hdis _ hν
  let ξ := J μ ⊓ J ν
  let : IsFiniteMeasure ξ := isFiniteMeasure_of_le (J μ) inf_le_left
  have hξ : CountablyGeneratedAC T ξ := (readout_disjointRNSection_mem_image hD θ hθ hdis _ hμ).mono inf_le_left
  have hdμ : W.map ξ ≤ μ := (readout_originalDecoder_mono hD (inf_le_left : ξ ≤ J μ)).trans_eq
    (readout_disjointRNSection_recovers hD θ hdis _ hμ)
  have hdν : W.map ξ ≤ ν := (readout_originalDecoder_mono hD (inf_le_right : ξ ≤ J ν)).trans_eq
    (readout_disjointRNSection_recovers hD θ hdis _ hν)
  have hl : J (μ ⊓ ν) ≤ ξ := le_inf (readout_disjointRNSection_mono hD θ inf_le_left)
    (readout_disjointRNSection_mono hD θ inf_le_right)
  apply Measure.eq_of_le_of_measure_univ_eq hl
  rw [readout_disjointRNSection_mass hD θ hdis _ hμν, ← hD.imageMass ξ hξ]
  exact le_antisymm
    ((le_trans (by rw [readout_disjointRNSection_recovers hD θ hdis _ hμν]) (readout_originalDecoder_mono hD hl)) univ)
    ((le_inf hdμ hdν) univ)


theorem readout_disjointRNSection_row_indicator (hD : ExactProjectionReadout Kf W)
    (θ : I → Measure Ω) [∀ i, IsFiniteMeasure (θ i)]
    (hdis : Pairwise (Function.onFun Measure.MutuallySingular (readout_decodedPrincipalRows hD θ)))
    (i : I) {C : Set X} (hC : MeasurableSet C) :
    letI := readout_originalDecoder_isFiniteMeasure hD (θ i)
    readout_disjointRNSection hD θ ((W.map (θ i)).restrict C) =
      finiteBandPart (Kf C) (θ i) := by
  let r := readout_decodedPrincipalRows hD θ
  let ν := (r i).restrict C
  let : IsFiniteMeasure (W.map (θ i)) := readout_originalDecoder_isFiniteMeasure hD (θ i)
  have hi : principalRowPiece r ν i = ν := by
    apply le_antisymm (finiteBandPart_le _ _)
    exact finiteBandPart_greatest (fun _ : Unit => r i)
      ((CountablyGeneratedAC.generator (fun _ : Unit => r i) ()).mono Measure.restrict_le_self) le_rfl
  have hz (j : I) (hji : j ≠ i) : principalRowPiece r ν j = 0 := by
    apply finiteBandPart_eq_zero_of_singular
    intro _
    exact (hdis hji.symm).restrict C
  ext H hH
  change readout_disjointRNSection hD θ ν H = _
  rw [readout_disjointRNSection, Measure.sum_apply _ hH, tsum_eq_single i]
  · rw [hi]
    exact congrArg (fun σ : Measure Ω => σ H) (readout_principalRNSection_indicator hD (θ i) hC)
  · intro j hji
    rw [hz j hji]
    have he : readout_principalRNSection hD (θ j) (0 : Measure X) = 0 :=
      Measure.measure_univ_eq_zero.mp (readout_principalRNSection_mass hD
        (Measure.absolutelyContinuous_of_le (bot_le : (⊥ : Measure X) ≤ W.map (θ j))))
    rw [he]
    rfl



#print axioms readout_disjointRNSection_recovers
#print axioms readout_disjointRNSection_inf
#print axioms readout_disjointRNSection_row_indicator
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
noncomputable section
universe us uo ux uy uk
variable {S : Type us} {Ω : Type uo} {X : Type ux} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : S → X} {q : Ω → X}

def partialRowMark (hp : Measurable p)
    (r : SupportedPartialRow (measurablePullbackBase hp) P univ) : MeasurableBasePatch X :=
  let e := MeasurableSpace.measurableSet_comap.mp r.measurablePatch
  ⟨Classical.choose e,(Classical.choose_spec e).1⟩

theorem partialRowMark_preimage (hp : Measurable p)
    (r : SupportedPartialRow (measurablePullbackBase hp) P univ) : p ⁻¹' (partialRowMark hp r).1 = r.patch :=
  (Classical.choose_spec (MeasurableSpace.measurableSet_comap.mp r.measurablePatch)).2

theorem markedPartialRow_prescribed_event_source (hp : Measurable p) (hq : Measurable q)
    (m : Measure X) (hqm : ∀ y, (T y).map q = m)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hEq : p ⁻¹' A = p ⁻¹' B) (y : Y) (hm : (P y).map p = m) :
    (T y).restrict (q ⁻¹' A) = (T y).restrict (q ⁻¹' B) := by
  have hRel (D E : Set X) (hD : MeasurableSet D) (hE : MeasurableSet E)
      (hh : p ⁻¹' D = p ⁻¹' E) : (T y) (q ⁻¹' (D \ E)) = 0 := by
    rw [← Measure.map_apply hq (hD.diff hE),hqm,← hm,Measure.map_apply hp (hD.diff hE),
      preimage_sdiff,hh,sdiff_self,measure_empty]
  apply Measure.restrict_congr_set
  change ∀ᵐ u ∂T y, (u ∈ q ⁻¹' A) = (u ∈ q ⁻¹' B)
  rw [ae_iff]
  have he : {u | (u ∈ q ⁻¹' A) ≠ (u ∈ q ⁻¹' B)} = q ⁻¹' (A \ B) ∪ q ⁻¹' (B \ A) := by
    ext u
    change ((u ∈ q ⁻¹' A) ≠ (u ∈ q ⁻¹' B)) ↔ _
    rw [preimage_sdiff,preimage_sdiff]
    simp only [Set.mem_union,Set.mem_sdiff,Ne]
    tauto
  rw [he]
  exact measure_union_null (hRel A B hA hB hEq) (hRel B A hB hA hEq.symm)

/-- The actual arbitrary-rank marked section, extending any prescribed
disjoint family of physical partial rows. The equality is tested by
the transported original-event band, not an assumed spatial decoding. -/
theorem markedSection_with_prescribed_rows [Nonempty Y]
    (hp : Measurable p) (hq : Measurable q) (m : Measure X) [IsFiniteMeasure m]
    (hm : ∀ y, (P y).map p = m) (hqm : ∀ y, (T y).map q = m) (hFull : GeneratedCompleteLiftFamily P p m)
    (hF : PastingsClosed (measurablePullbackBase hp) P) (hM : MarkedBasePasting P T p q)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (D : MarkedBandPositiveDecoder P T p q)
    (hCorr : CompleteSourceBandCorrespondence.{us,uo,ux,uy,uy,uk}
      (markedPartialRowRepresentation hp hq m hm hqm hF hM hT) D.toArrow)
    (S₀ : Set (SupportedPartialRow (measurablePullbackBase hp) P univ))
    (hn₀ : ∀ r ∈ S₀, sourcePartial (measurablePullbackBase hp) P r ≠ 0)
    (hs₀ : S₀.Pairwise (Function.onFun Measure.MutuallySingular (sourcePartial (measurablePullbackBase hp) P))) :
    ∃ I : (ν : Measure S) → [IsFiniteMeasure ν] → Measure Ω,
      MarkedGlobalLinearSectionSpec P T p q D.toArrow.map I ∧
      ∀ r ∈ S₀, ∀ (A : Set X), MeasurableSet A → p ⁻¹' A = r.patch →
        ∀ (C : Set S), MeasurableSet C →
        I ((sourcePartial (measurablePullbackBase hp) P r).restrict C) =
          finiteBandPart (partialRowBandImage (markedPartialRowRepresentation hp hq m hm hqm hF hM hT)
            (sourceEventFamily P C)) ((T r.row).restrict (q ⁻¹' A)) := by
  let b := measurablePullbackBase hp
  let R := markedPartialRowRepresentation hp hq m hm hqm hF hM hT
  let hRead := marked_projection_readout hp hq D hCorr
  obtain ⟨Z,hS₀,_,hS,hspan⟩ := maximalDisjointPartialRows_spanning P
    (sourcePartial_exists_AC P hp m hm (hFull.acComplete hp)) S₀ hn₀ hs₀
  let θ (s : Z) := (T s.1.row).restrict (q ⁻¹' (partialRowMark hp s.1).1)
  let : ∀ s, IsFiniteMeasure (θ s) := fun _ => inferInstanceAs (IsFiniteMeasure ((T _).restrict _))
  have hθ (s : Z) : CountablyGeneratedAC T (θ s) :=
    (CountablyGeneratedAC.generator T s.1.row).mono Measure.restrict_le_self
  have he (s : Z) : D.toArrow.map (θ s) = sourcePartial b P s.1 := by
    exact (markedDecoder_physical_partial hp hq m hqm D.toArrow_is_marked s.1.row
      (partialRowMark hp s.1).2).trans
      (congrArg (fun B : Set S => (P s.1.row).restrict B) (partialRowMark_preimage hp s.1))
  have hrows : readout_decodedPrincipalRows hRead θ = fun s : Z => sourcePartial b P s.1 := funext he
  have hd : Pairwise (Function.onFun Measure.MutuallySingular (readout_decodedPrincipalRows hRead θ)) := by
    rw [hrows]
    intro i j hij
    exact hS i.2 j.2 (fun e => hij (Subtype.ext e))
  have hcover (ν : Measure S) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC P ν) :
      CountablyGeneratedAC (readout_decodedPrincipalRows hRead θ) ν := by
    rw [hrows]
    exact hspan ν hν
  let F (ν : Measure S) [IsFiniteMeasure ν] := readout_disjointRNSection hRead θ ν
  have hFin (ν : Measure S) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC P ν) : IsFiniteMeasure (F ν) :=
    readout_disjointRNSection_finite hRead θ hd ν (hcover ν hν)
  have hImg (ν : Measure S) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC P ν) : CountablyGeneratedAC T (F ν) :=
    readout_disjointRNSection_mem_image hRead θ hθ hd ν (hcover ν hν)
  have hRec (ν : Measure S) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC P ν) :
      letI := hFin ν hν
      D.toArrow.map (F ν) = ν := readout_disjointRNSection_recovers hRead θ hd ν (hcover ν hν)
  have hBase (ν : Measure S) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC P ν) :
      (F ν).map q = ν.map p := by
    let : IsFiniteMeasure (F ν) := hFin ν hν
    exact (D.toArrow_is_marked.marginal _ (hImg ν hν)).symm.trans
      (congrArg (fun a : Measure S => a.map p) (hRec ν hν))
  refine ⟨F,⟨hFin,hBase,hImg,hRec,readout_disjointRNSection_add hRead θ,
    readout_disjointRNSection_smul hRead θ⟩,?_⟩
  intro r hr Ar hAr heAr C hC
  let i : Z := ⟨r,hS₀ hr⟩
  let : IsFiniteMeasure (D.toArrow.map (θ i)) := hRead.finite _
  have hCongr (α β : Measure S) [IsFiniteMeasure α] [IsFiniteMeasure β] (e : α = β) : F α = F β := by
    subst β
    rfl
  have hR := (hCongr _ _ (congrArg (fun σ : Measure S => σ.restrict C) (he i).symm)).trans
    (readout_disjointRNSection_row_indicator hRead θ hd i hC)
  have hqe : θ i = (T r.row).restrict (q ⁻¹' Ar) :=
    markedPartialRow_prescribed_event_source hp hq m hqm (partialRowMark hp r).2 hAr
      ((partialRowMark_preimage hp r).trans heAr.symm) r.row (hm r.row)
  exact hR.trans (finiteDecoder_congr (D := fun ν _ => finiteBandPart
    (partialRowBandImage R (sourceEventFamily P C)) ν) _ _ hqe)

#print axioms markedPartialRow_prescribed_event_source
#print axioms markedSection_with_prescribed_rows
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
noncomputable section
variable {S Ω X Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : S → X} {q : Ω → X}

theorem PositiveBandArrow.toSignedLinear_base (D : PositiveBandArrow T P) (hp : Measurable p) (hq : Measurable q)
    (hM : ∀ (ν : Measure Ω) [IsFiniteMeasure ν], CountablyGeneratedAC T ν → (D.map ν).map p = ν.map q) :
    SignedBandMapBase D.toSignedLinear q p := by
  intro s C hC
  let u := s.1.toJordanDecomposition.posPart
  let v := s.1.toJordanDecomposition.negPart
  have hh := (signed_parts_sum T s.1).mp ((signedGeneratedBand_mem_iff T s.1).mp s.2)
  let : IsFiniteMeasure (D.map u) := D.finite u hh.1
  let : IsFiniteMeasure (D.map v) := D.finite v hh.2
  have he : s.1 = u.toSignedMeasure - v.toSignedMeasure := signed_eq_diff_parts s.1
  have hBase (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν) :
      (D.map ν) (p ⁻¹' C) = ν (q ⁻¹' C) := by
    rw [← Measure.map_apply hp hC,hM ν hν,Measure.map_apply hq hC]
  change (D.signedVal s) (p ⁻¹' C) = s.1 (q ⁻¹' C)
  rw [D.signedVal_diff s u v hh.1 hh.2 he]
  conv_rhs => rw [he]
  simp only [PositiveBandArrow.asSigned,sub_apply,Measure.toSignedMeasure_apply_measurable (hp hC),
    Measure.toSignedMeasure_apply_measurable (hq hC),Measure.real,hBase u hh.1,hBase v hh.2]

structure SignedMarkedLeftInverse (P : Y → Measure S) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)] (p : S → X) (q : Ω → X)
    (F : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P) : Prop where
  positive : SignedBandMapPositive F
  base : SignedBandMapBase F q p
  row : ∀ y, (F ⟨(T y).toSignedMeasure,signed_toSignedMeasure_mem T _ (CountablyGeneratedAC.generator T y)⟩).1 =
    (P y).toSignedMeasure

theorem SignedMarkedLeftInverse.toArrow_spec (hp : Measurable p) (hq : Measurable q)
    {F : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P} (h : SignedMarkedLeftInverse P T p q F) :
    MarkedPositiveArrowDecoder P T p q (signedBandArrow F h.positive) := by
  refine ⟨?_,?_⟩
  · intro y
    change signedBandArrowMeasure F h.positive (T y) = _
    apply finite_toSignedMeasure_injective
    rw [signedBandArrowMeasure_signed_in_band F h.positive _ (CountablyGeneratedAC.generator T y),h.row]
  · intro ν _ hν
    change (signedBandArrowMeasure F h.positive ν).map p = ν.map q
    ext C hC
    rw [Measure.map_apply hp hC,Measure.map_apply hq hC]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    have he := congrArg (fun s : SignedMeasure S => s (p ⁻¹' C)) (signedBandArrowMeasure_signed_in_band F h.positive _ hν)
    rw [h.base _ C hC] at he
    simpa only [Measure.toSignedMeasure_apply_measurable (hp hC),Measure.toSignedMeasure_apply_measurable (hq hC),
      Measure.real] using he

theorem markedSignedDecoder_existsUnique
    (hp : Measurable p) (hq : Measurable q) (m : Measure X) [IsFiniteMeasure m]
    (hm : ∀ y, (P y).map p = m) (hqm : ∀ y, (T y).map q = m) (hFull : ACCompleteLiftFamily P p m)
    (hF : PastingsClosed (measurablePullbackBase hp) P) (hM : MarkedBasePasting P T p q)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (D : PositiveBandArrow T P) (hD : MarkedPositiveArrowDecoder P T p q D) :
    SignedMarkedLeftInverse P T p q D.toSignedLinear ∧
      ∀ F, SignedMarkedLeftInverse P T p q F → F = D.toSignedLinear := by
  refine ⟨⟨D.toSignedLinear_positive,D.toSignedLinear_base hp hq hD.marginal,?_⟩,?_⟩
  · intro y
    let hu := CountablyGeneratedAC.generator T y
    let : IsFiniteMeasure (D.map (T y)) := D.finite _ hu
    exact (D.signedVal_positive _ hu).trans (finite_signed_conversion_congr (hD.row y))
  · intro F h
    rw [← signedBandArrow_toSignedLinear F h.positive]
    exact original_marked_signed_decoder_unique P T hp hq m hm hqm hFull hF hM hT (h.toArrow_spec hp hq) hD

#print axioms markedSignedDecoder_existsUnique
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
noncomputable section
variable {X Ω B Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

/-- The marked hull prescription is the two-meet rule on the actual
availability branch and base-linearity on its certified forced complement. -/
def MarkedHullPrescription (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)] (p : X → B) (q : Ω → B) (m : Measure B)
    (y₀ : Y) (E : Measure X → Measure Ω) : Prop :=
  ∃ J : Set (AvailabilityCrossTest X Y), J.Countable ∧
    let A := ⋃ j : J, availabilityCross P p m j.1
    let P' (y : Y) := (P y).restrict (p ⁻¹' A)
    let T' (y : Y) := (T y).restrict (q ⁻¹' A)
    let r := (P y₀).restrict (p ⁻¹' Aᶜ)
    let θ := (T y₀).restrict (q ⁻¹' Aᶜ)
    MeasurableSet A ∧ (∀ i, m (availabilityCross P p m i \ A) = 0) ∧ UniformForcedTrace P p Aᶜ ∧
    (∃ a c, PartialAvailableRow P p m A a ∧ PartialAvailableRow P p m A c ∧ a.MutuallySingular c) ∧
    ∃ E₁ E₀ : Measure X → Measure Ω,
      (∀ y z, E₁ (P' y ⊓ P' z) = T' y ⊓ T' z) ∧
      (∀ {f : B → ℝ≥0∞}, Measurable f → E₀ (r.withDensity (f ∘ p)) = θ.withDensity (f ∘ q)) ∧
      E = markedStitchedExtension (p := p) A E₁ E₀ ∧
      ∀ F F₁ F₀ : Measure X → Measure Ω,
        (∀ y z, F₁ (P' y ⊓ P' z) = T' y ⊓ T' z) →
        (∀ {f : B → ℝ≥0∞}, Measurable f → F₀ (r.withDensity (f ∘ p)) = θ.withDensity (f ∘ q)) →
        F = markedStitchedExtension (p := p) A F₁ F₀ →
        ∀ ν, InMeasureSolidHull P p m ν → F ν = E ν

theorem original_marked_nonlinear_with_prescription (P : Y → Measure X) (T : Y → Measure Ω)
    [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)] [Nonempty Y]
    {p : X → B} {q : Ω → B} (hp : Measurable p) (hq : Measurable q) (m : Measure B)
    [IsFiniteMeasure m] (hm : ∀ y, (P y).map p = m) (hqm : ∀ y, (T y).map q = m)
    (hFull : GeneratedCompleteLiftFamily P p m)
    (hF : PastingsClosed (measurablePullbackBase hp) P) (hP : MarkedBasePasting P T p q)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z)) (y₀ : Y) :
    ∃ (D : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure X)
      (E : Measure X → Measure Ω)
      (hD : MarkedGlobalPositiveDecoderSpec P T p q D)
      (hE : MarkedGlobalNonlinearSpec P T p q m D E)
      (SD : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P),
      MarkedGlobalSignedDecodeSpec P T hp hq m hD hE SD ∧ MarkedHullPrescription P T p q m y₀ E := by
  obtain ⟨J,hJ,hA,hInside,hTrace,⟨ρ,η,hρ,hη,hs⟩,_,hconst,h0,D₁,S₁,E₁,h1,hE₁⟩ :=
    original_marked_rank_split_and_forced_extension P T hp hq m hm hqm hFull hF hP hT y₀
  let A := ⋃ j : J, availabilityCross P p m j.1
  let P' (y : Y) := (P y).restrict (p ⁻¹' A)
  let T' (y : Y) := (T y).restrict (q ⁻¹' A)
  let r := (P y₀).restrict (p ⁻¹' Aᶜ)
  let θ := (T y₀).restrict (q ⁻¹' Aᶜ)
  let D₀ := recodeByBase q p (m.restrict Aᶜ) r
  let I₀ := recodeByBase p q (m.restrict Aᶜ) θ
  let : ∀ y, IsFiniteMeasure (P' y) := fun _ => inferInstanceAs (IsFiniteMeasure ((P _).restrict _))
  let : ∀ y, IsFiniteMeasure (T' y) := fun _ => inferInstanceAs (IsFiniteMeasure ((T _).restrict _))
  have hpm (y : Y) : (P' y).map p = m.restrict A := by
    change ((P y).restrict (p ⁻¹' A)).map p = _
    rw [←Measure.restrict_map hp hA,hm y]
  have htm (y : Y) : (T' y).map q = m.restrict A := by
    change ((T y).restrict (q ⁻¹' A)).map q = _
    rw [←Measure.restrict_map hq hA,hqm y]
  have hFull' := generatedComplete_restrictBase P hp m hm hFull hA
  have hF' := generatedComplete_implies_paste P' hp (m.restrict A) hpm hFull'
  have hP' := markedBasePasting_restrict_branch P T hp hq m hm hqm hF hP hT hA hTrace y₀
  have hSing := singularRowsOnBranch_restrictBase P hp m hA hFull' hρ hη hs
  have hIso := markedBranch_isometry_of_forced P T hp hq m hm hqm hF hP hT hA hTrace
  have hb (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T' ν) : (D₁ ν).map p = ν.map q :=
    markedBranch_decoder_base P' T' hp hq (m.restrict A) hpm htm hFull' hF' hP' hSing hIso h1 ν hν
  let D (ν : Measure Ω) [IsFiniteMeasure ν] := markedStitchedDecode (q := q) A D₁ D₀ ν
  let E := markedStitchedExtension (p := p) A E₁ I₀
  have hD : MarkedGlobalPositiveDecoderSpec P T p q D :=
    markedStitchedDecode_spec P T hp hq m hA h0 (fun y => (hconst y).1) (fun y => (hconst y).2) y₀ h1 hb
  have hE : MarkedGlobalNonlinearSpec P T p q m D E :=
    markedStitchedExtension_spec P T hp hq m hA h0 (fun y => (hconst y).1) (fun y => (hconst y).2) y₀ hE₁ hb hD
  obtain ⟨SD,hSD⟩ := markedGlobalDecoder_signed hp hq m hD hE
  refine ⟨D,E,hD,hE,SD,hSD,⟨J,hJ,hA,hInside,hTrace,⟨ρ,η,hρ,hη,hs⟩,E₁,I₀,
    hE₁.twoMeet,h0.baseLinear,rfl,?_⟩⟩
  intro F F₁ F₀ hF₁ hF₀ hSplit ν hν
  let Bν := ν.restrict (p ⁻¹' A)
  let Rν := ν.restrict (p ⁻¹' Aᶜ)
  have hBA : CountablyGeneratedAC P' Bν := by
    obtain ⟨K,hK,hAC⟩ := hν.1
    refine ⟨K,hK,?_⟩
    change Bν ≪ Measure.sum (fun j : K => (P j.1).restrict (p ⁻¹' A))
    rw [← Measure.restrict_sum _ (hp hA)]
    exact hAC.restrict (p ⁻¹' A)
  have hBM : Bν.map p ≤ m.restrict A := by
    change (ν.restrict (p ⁻¹' A)).map p ≤ _
    rw [← Measure.restrict_map hp hA]
    exact Measure.restrict_mono Subset.rfl hν.2
  have hRAC : Rν ≪ r := by
    obtain ⟨K,hK,hAC⟩ := hν.1
    have ha := hAC.restrict (p ⁻¹' Aᶜ)
    rw [Measure.restrict_sum _ (hp hA.compl)] at ha
    exact ha.trans (Measure.absolutelyContinuous_sum_left
      (fun j : K => ((hconst j.1).1.symm ▸ Measure.AbsolutelyContinuous.refl r)))
  let : IsFiniteMeasure ν := measure_solidHull_finite hp hν.2
  have hFirst : F₁ Bν = E₁ Bν := hE₁.uniqueByTwoMeets F₁ hF₁ Bν ⟨hBA,hBM⟩
  have hSecond : F₀ Rν = I₀ Rν := h0.uniqueSectionByBaseLinearity F₀ hF₀ Rν hRAC
  rw [hSplit]
  change F₁ Bν + F₀ Rν = E₁ Bν + I₀ Rν
  rw [hFirst,hSecond]

#print axioms original_marked_nonlinear_with_prescription
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
noncomputable section
universe us uo ux uy ui uk
variable {S : Type us} {Ω : Type uo} {X : Type ux} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
variable (P : Y → Measure S) (T : Y → Measure Ω) [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : S → X} {q : Ω → X} (hp : Measurable p) (hq : Measurable q) (μ : Measure X) [IsFiniteMeasure μ]

/-- The marked case of 11.3.1 at arbitrary rank. The marked projection
on a physical base cut is used, including where the rank is one. -/
theorem metricDecodingMarked [Nonempty Y]
    (hP : ∀ y, (P y).map p = μ) (hQ : ∀ y, (T y).map q = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (hM : MarkedBasePasting P T p q)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z)) :
    ∃ (D : MarkedBandPositiveDecoder P T p q) (A : PartialRowRepresentation P T p)
      (E : Measure S → Measure Ω) (y₀ : Y)
      (hD : MarkedGlobalPositiveDecoderSpec P T p q D.toArrow.map)
      (hE : MarkedGlobalNonlinearSpec P T p q μ D.toArrow.map E),
      (∀ j y, A.out j y = (T y).restrict (q ⁻¹' j.1)) ∧
      CompleteSourceBandCorrespondence.{us,uo,ux,uy,ui,uk} A D.toArrow ∧
      SignedMarkedLeftInverse P T p q D.toArrow.toSignedLinear ∧
      (∀ L, SignedMarkedLeftInverse P T p q L → L = D.toArrow.toSignedLinear) ∧
      MarkedGlobalSignedDecodeSpec P T hp hq μ hD hE D.toArrow.toSignedLinear ∧
      MarkedHullPrescription P T p q μ y₀ E ∧
      ∀ S₀ : Set (SupportedPartialRow (measurablePullbackBase hp) P univ),
        (∀ r ∈ S₀, sourcePartial (measurablePullbackBase hp) P r ≠ 0) →
        S₀.Pairwise (Function.onFun Measure.MutuallySingular (sourcePartial (measurablePullbackBase hp) P)) →
        ∃ (I : (ν : Measure S) → [IsFiniteMeasure ν] → Measure Ω)
          (hI : MarkedGlobalLinearSectionSpec P T p q D.toArrow.map I)
          (SI : signedGeneratedBand P →ₗ[ℝ] signedGeneratedBand T),
          MarkedGlobalSignedSectionSpec hp hq hD hI SI ∧
          SignedBandMapBase SI p q ∧
          ∀ r ∈ S₀, ∀ (B : Set X), MeasurableSet B → p ⁻¹' B = r.patch →
            ∀ (C : Set S), MeasurableSet C →
            I ((sourcePartial (measurablePullbackBase hp) P r).restrict C) =
              finiteBandPart (partialRowBandImage A (sourceEventFamily P C)) ((T r.row).restrict (q ⁻¹' B)) := by
  let y₀ := Classical.choice ‹Nonempty Y›
  let hF := generatedComplete_implies_paste P hp μ hP hFull
  let hAC := hFull.acComplete hp
  let A := markedPartialRowRepresentation hp hq μ hP hQ hF hM hT
  obtain ⟨D₀,E,hD₀,hE₀,SD,hSD,hPres⟩ :=
    original_marked_nonlinear_with_prescription P T hp hq μ hP hQ hFull hF hM hT y₀
  let D : MarkedBandPositiveDecoder P T p q :=
    ⟨fun ν _ _ => D₀ ν, hD₀.finite hp hq, hD₀.mem, fun u v _ _ _ _ => hD₀.add u v,
      fun c u _ _ => hD₀.smul c u, hD₀.row, hD₀.base⟩
  have hD : MarkedGlobalPositiveDecoderSpec P T p q D.toArrow.map :=
    ⟨D.toArrow_is_marked.marginal,D.toArrow.mem,D.toArrow_is_marked.row,D.toArrow.add,D.toArrow.smul⟩
  have hE : MarkedGlobalNonlinearSpec P T p q μ D.toArrow.map E := by
    refine ⟨hE₀.finite,hE₀.mem,hE₀.base,?_,hE₀.row,hE₀.mono,hE₀.inf,hE₀.sup,hE₀.distance⟩
    intro ν hν
    let : IsFiniteMeasure (E ν) := hE₀.finite ν hν
    exact (D.toArrow_agrees _ (hE₀.mem ν hν)).trans (hE₀.recover ν hν)
  have hMass (y : Y) : T y univ = P y univ := by
    simpa only [Measure.map_apply hp MeasurableSet.univ,Measure.map_apply hq MeasurableSet.univ,
      preimage_univ] using congrArg (fun σ : Measure X => σ univ) ((hQ y).trans (hP y).symm)
  obtain ⟨D₁,I₁,E₁,hD₁,hI₁,hE₁,SI₁,hSD₁,hSI₁⟩ :=
    original_marked_global_decoder_section_stitch P T hp hq μ hP hQ hFull hF hM hT y₀
  let D₁a := hD₁.toPositiveArrow hp hq
  have hD₁m : MarkedPositiveArrowDecoder P T p q D₁a := ⟨hD₁.row,hD₁.base⟩
  have hSurj (r : Measure S) [IsFiniteMeasure r] (hr : CountablyGeneratedAC P r) :
      ∃ (ν : Measure Ω) (_hν : IsFiniteMeasure ν), CountablyGeneratedAC T ν ∧ D.toArrow.map ν = r := by
    let : IsFiniteMeasure (I₁ r) := hI₁.finite r hr
    have hIR := hI₁.image r hr
    have hSame := original_marked_decoder_unique_on_generated_band P T hp hq μ hP hQ hAC hF hM hT
      D.toArrow_is_marked hD₁m (I₁ r) hIR
    exact ⟨I₁ r,inferInstance,hIR,hSame.trans (hI₁.recover r hr)⟩
  have hRow (B : MeasurableBasePatch X) (y : Y) :
      D.toArrow.map (A.out B y) = (P y).restrict (p ⁻¹' B.1) :=
    markedDecoder_physical_partial hp hq μ hQ D.toArrow_is_marked y B.2
  have hCorr : CompleteSourceBandCorrespondence.{us,uo,ux,uy,ui,uk} A D.toArrow :=
    complete_source_band_correspondence hp μ hP hAC hMass A D.toArrow hRow
      (D.toArrow_is_marked.mass hp hq) (markedBandPositiveDecoder_toArrow_transfers_control hp hq D) hSurj
  have hCorrY : CompleteSourceBandCorrespondence.{us,uo,ux,uy,uy,uk} A D.toArrow :=
    complete_source_band_correspondence hp μ hP hAC hMass A D.toArrow hRow
      (D.toArrow_is_marked.mass hp hq) (markedBandPositiveDecoder_toArrow_transfers_control hp hq D) hSurj
  obtain ⟨hL,hUnique⟩ := markedSignedDecoder_existsUnique hp hq μ hP hQ hAC hF hM hT D.toArrow D.toArrow_is_marked
  obtain ⟨SD',hSD'⟩ := markedGlobalDecoder_signed hp hq μ hD hE
  have hSameSD : SD' = D.toArrow.toSignedLinear := by
    apply bandLinear_ext_on_positive
    intro ν _ hν
    apply Subtype.ext
    exact (hSD'.positive ν hν).trans (D.toArrow.signedVal_positive ν hν).symm
  refine ⟨D,A,E,y₀,hD,hE,fun j y => rfl,hCorr,hL,hUnique,hSameSD ▸ hSD',hPres,?_⟩
  intro S₀ hn₀ hs₀
  obtain ⟨I,hI,hLine⟩ := markedSection_with_prescribed_rows hp hq μ hP hQ hFull hF hM hT D hCorrY S₀ hn₀ hs₀
  obtain ⟨SI,hSI⟩ := markedGlobalSignedSection_of_positive hp hq hD hI
  have hSIeq : SI = hI.toPositiveArrow.toSignedLinear := by
    apply bandLinear_ext_on_positive
    intro ν _ hν
    apply Subtype.ext
    exact (hSI.positive ν hν).trans (hI.toPositiveArrow.signedVal_positive ν hν).symm
  exact ⟨I,hI,SI,hSI,hSIeq.symm ▸ hI.toPositiveArrow.toSignedLinear_base hq hp hI.base,hLine⟩

#print axioms metricDecodingMarked
end
end InvariantsAndUniversality.MeasureGeometry
