import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
Invariants and Universality §11.9.8, new:atom:dp45, proof lines 32–36
in Source/iu-viii-main-maharam.tex at 6719071f005f8d9ae67db861c070d963ec04c29b.
Counting the countable-type laws on the Borel square by joining operators.
-/

open MeasureTheory Set Function Filter Cardinal TopologicalSpace
open scoped ENNReal symmDiff

namespace DP45
noncomputable section

/-- A countable generating family modulo null sets gives separable real L¹.
Here the hypothesis is the expansion of AbsoluteMeasuredGenerators from
PrintedCompactBanachMaharamMonotonicity. -/
theorem secondCountableLp_of_countable_mod_null {X : Type} [m : MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (S : Set (Set X)) (hS : S.Countable)
    (hgen : (∀ V ∈ S, MeasurableSet V) ∧ ∀ A : Set X, MeasurableSet A →
      ∃ B : Set X, MeasurableSet[MeasurableSpace.generateFrom S] B ∧ A =ᵐ[μ] B) :
    SecondCountableTopology (Lp ℝ 1 μ) := by
  have hm := MeasurableSpace.generateFrom_le hgen.1
  have hsep : @MeasureTheory.IsSeparable X (MeasurableSpace.generateFrom S) (μ.trim hm) := by
    let : MeasurableSpace X := MeasurableSpace.generateFrom S
    have : MeasurableSpace.CountablyGenerated X := ⟨S, hS, rfl⟩
    infer_instance
  obtain ⟨D, hD, hmeas, happrox⟩ :=
    @exists_countable_measureDense X (MeasurableSpace.generateFrom S) (μ.trim hm) hsep
  have : MeasureTheory.IsSeparable μ := by
    refine ⟨D, hD, fun A hA => hm _ (hmeas A hA), ?_⟩
    intro A hA _ ε hε
    obtain ⟨B, hB, heq⟩ := hgen.2 A hA
    obtain ⟨C, hC, hlt⟩ := happrox B hB
      (by rw [trim_measurableSet_eq hm hB]; exact measure_ne_top μ B) ε hε
    refine ⟨C, hC, ?_⟩
    rw [measure_congr (ae_eq_set_symmDiff heq (EventuallyEq.rfl (f := C)))]
    exact lt_of_le_of_lt (le_trim hm) hlt
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  infer_instance

/-- For each marginal, composition is an isometric embedding in the L¹ of
the joining. Consequently both marginals have separable L¹. -/
theorem secondCountableLp_marginal {Z X : Type} [MeasurableSpace Z] [MeasurableSpace X]
    {θ : Measure Z} {μ : Measure X} {p : Z → X}
    [SecondCountableTopology (Lp ℝ 1 θ)] (hp : MeasurePreserving p θ μ) :
    SecondCountableTopology (Lp ℝ 1 μ) :=
  (Lp.isometry_compMeasurePreserving (E := ℝ) (p := 1) hp).isEmbedding.secondCountableTopology

private theorem mk_separable_le {E : Type} [MetricSpace E] [SeparableSpace E] [Nonempty E] :
    #E ≤ 𝔠 := by
  let c : E → ℕ → ℝ := fun x n => dist x (denseSeq E n)
  have h : Injective c := by
    intro x y he
    have heq : (fun z => dist x z) = (fun z => dist y z) :=
      (denseRange_denseSeq E).equalizer (continuous_const.dist continuous_id)
        (continuous_const.dist continuous_id) he
    exact (dist_eq_zero.mp (by simpa using congrFun heq y))
  refine (mk_le_of_injective h).trans ?_
  rw [mk_arrow, lift_id, lift_id, mk_real, mk_nat, continuum_power_aleph0]

/-- The joining operator J sends f to the conditional mean of f ∘ p
given the second coordinate q, represented on the second L¹. -/
theorem exists_joining_operator {X Y Z : Type} [MeasurableSpace X]
    [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z]
    {θ : Measure Z} [IsFiniteMeasure θ] {μ : Measure X} [IsFiniteMeasure μ]
    {ν : Measure Y} {p : Z → X} {q : Z → Y}
    (hp : MeasurePreserving p θ μ) (hq : MeasurePreserving q θ ν) :
    ∃ J : Lp ℝ 1 μ → Lp ℝ 1 ν, Continuous J ∧
      ∀ (A : Set X) (B : Set Y) (hA : MeasurableSet A), MeasurableSet B →
        (∫ y in B, J (indicatorConstLp 1 hA (measure_ne_top μ A) (1 : ℝ)) y ∂ν) =
          θ.real (p ⁻¹' A ∩ q ⁻¹' B) := by
  let hm : mY.comap q ≤ mZ := hq.measurable.comap_le
  let P := Lp.compMeasurePreserving (E := ℝ) (p := 1) p hp
  let Q := Lp.compMeasurePreserving (E := ℝ) (p := 1) q hq
  let T := condExpL1CLM ℝ hm θ
  have hfactor (f : Lp ℝ 1 μ) : ∃ g : Lp ℝ 1 ν, Q g = T (P f) := by
    have h := aestronglyMeasurable_condExpL1CLM (hm := hm) (P f)
    obtain ⟨u, hu, hcomp⟩ := h.stronglyMeasurable_mk.exists_eq_measurable_comp
    have hae : (T (P f) : Z → ℝ) =ᵐ[θ] u ∘ q := h.ae_eq_mk.trans (Eventually.of_forall
      (fun z => congrFun hcomp z))
    have huLp : MemLp u 1 ν := by
      rw [memLp_one_iff_integrable, ← hq.integrable_comp hu.aestronglyMeasurable]
      exact (memLp_one_iff_integrable.mp (Lp.memLp (T (P f)))).congr hae
    exact ⟨huLp.toLp u, Lp.ext ((huLp.comp_measurePreserving hq).coeFn_toLp.trans hae.symm)⟩
  choose J hJ using hfactor
  refine ⟨J, ?_, ?_⟩
  · have hQ : Isometry Q := Lp.isometry_compMeasurePreserving hq
    apply hQ.isEmbedding.isInducing.continuous_iff.mpr
    rw [show (Q ∘ J) = (T ∘ P) from funext hJ]
    exact T.continuous.comp (Lp.isometry_compMeasurePreserving hp).continuous
  intro A B hA hB
  let f := indicatorConstLp 1 hA (measure_ne_top μ A) (1 : ℝ)
  have hAp := hp.measurable hA
  have hBq : MeasurableSet[mY.comap q] (q ⁻¹' B) := ⟨B, hB, rfl⟩
  have hPf : P f = indicatorConstLp 1 hAp (measure_ne_top θ _) (1 : ℝ) := by
    apply Lp.ext
    have hf : (f : X → ℝ) =ᵐ[μ] A.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
    refine (Lp.coeFn_compMeasurePreserving f hp).trans
      ((hp.quasiMeasurePreserving.ae_eq_comp hf).trans ?_)
    refine EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm
    exact Eventually.of_forall fun z => (Set.indicator_comp_right p
      (s := A) (g := fun _ => (1 : ℝ)) (x := z)).symm
  have hint (g : Lp ℝ 1 ν) :
      (∫ y in B, g y ∂ν) = ∫ z in q ⁻¹' B, Q g z ∂θ := by
    have h := setIntegral_map (μ := θ) (f := (g : Y → ℝ)) hB
      (by rw [hq.map_eq]; exact Lp.aestronglyMeasurable g) hq.measurable.aemeasurable
    rw [hq.map_eq] at h
    exact h.trans (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_compMeasurePreserving g hq).symm))
  change (∫ y in B, J f y ∂ν) = _
  rw [hint, hJ, show T = condExpL1CLM ℝ hm θ from rfl,
    setIntegral_condExpL1CLM (hm := hm) _ hBq, hPf,
    setIntegral_indicatorConstLp (hq.measurable hB), smul_eq_mul, mul_one]

section Square
variable {X : Type} [TopologicalSpace X] [m : MeasurableSpace X] [BorelSpace X]

/-- A compact set in an open subset of the square is covered by a finite
union of open rectangles inside the open set. Only this intermediate set
is asserted to belong to the ordinary product σ-algebra. -/
private theorem rectangle_between {K U : Set (X × X)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ W : Set (X × X), MeasurableSet[Prod.instMeasurableSpace] W ∧ K ⊆ W ∧ W ⊆ U := by
  have h (z : K) := (mem_nhds_prod_iff' (x := z.val.1) (y := z.val.2)).mp
    (hU.mem_nhds (hKU z.property))
  choose A B hAo hA hBo hB hAB using h
  let W (z : K) := A z ×ˢ B z
  have hcover : K ⊆ ⋃ z, W z :=
    fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hA ⟨z, hz⟩, hB ⟨z, hz⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W (fun z => (hAo z).prod (hBo z)) hcover
  refine ⟨⋃ z ∈ t, W z, ?_, ht, iUnion₂_subset fun z _ => hAB z⟩
  exact MeasurableSet.biUnion t.countable_toSet
    (fun z _ => (hAo z).measurableSet.prod (hBo z).measurableSet)

variable [m₂ : MeasurableSpace (X × X)]

private theorem open_le_of_trim_eq {θ η : Measure (X × X)} [θ.Regular]
    (hm : Prod.instMeasurableSpace ≤ m₂) (he : θ.trim hm = η.trim hm)
    {U : Set (X × X)} (hU : IsOpen U) : θ U ≤ η U := by
  rw [hU.measure_eq_iSup_isCompact θ]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  obtain ⟨W, hW, hKW, hWU⟩ := rectangle_between hK hU hKU
  calc
    θ K ≤ θ W := measure_mono hKW
    _ = η W := by rw [← trim_measurableSet_eq hm hW, he, trim_measurableSet_eq hm hW]
    _ ≤ η U := measure_mono hWU

variable [BorelSpace (X × X)]

/-- The full Borel σ-algebra may be strictly larger than the product one.
Equality on rectangles first gives equality on the product σ-algebra,
and then Radon regularity gives equality on open sets. -/
theorem radon_square_ext {θ η : Measure (X × X)}
    [IsFiniteMeasure θ] [θ.Regular] [η.Regular]
    (he : ∀ A B : Set X, MeasurableSet A → MeasurableSet B → θ (A ×ˢ B) = η (A ×ˢ B)) :
    θ = η := by
  have hm : Prod.instMeasurableSpace ≤ m₂ :=
    prod_le_borel_prod.trans OpensMeasurableSpace.borel_le
  have ht : θ.trim hm = η.trim hm := by
    apply Measure.ext_prod
    intro A B hA hB
    rw [trim_measurableSet_eq hm (hA.prod hB), trim_measurableSet_eq hm (hA.prod hB)]
    exact he A B hA hB
  exact Measure.OuterRegular.ext_isOpen fun _ hU =>
    le_antisymm (open_le_of_trim_eq hm ht hU) (open_le_of_trim_eq hm ht.symm hU)

/-- Dales–Plebanek, §11.9.8, fixed-pair bound. For given countable-type
marginals a joining is specified by the values of its operator on a
countable dense set in the first L¹, with values in the second L¹. -/
theorem fixedMarginals_le_continuum (μ ν : Measure X) [IsProbabilityMeasure μ]
    [SecondCountableTopology (Lp ℝ 1 μ)] [SecondCountableTopology (Lp ℝ 1 ν)] :
    #{θ : Measure (X × X) // IsProbabilityMeasure θ ∧ θ.Regular ∧
      θ.map Prod.fst = μ ∧ θ.map Prod.snd = ν} ≤ 𝔠 := by
  let D := {θ : Measure (X × X) // IsProbabilityMeasure θ ∧ θ.Regular ∧
    θ.map Prod.fst = μ ∧ θ.map Prod.snd = ν}
  have h (θ : D) := by
    have : IsProbabilityMeasure θ.val := θ.property.1
    exact exists_joining_operator (θ := θ.val) (μ := μ) (ν := ν)
      (p := Prod.fst) (q := Prod.snd) ⟨continuous_fst.measurable, θ.property.2.2.1⟩
      ⟨continuous_snd.measurable, θ.property.2.2.2⟩
  choose J hcont hrect using h
  let code : D → ℕ → Lp ℝ 1 ν := fun θ => J θ ∘ denseSeq (Lp ℝ 1 μ)
  have hinj : Injective code := by
    intro θ η he
    have hJ := (denseRange_denseSeq (Lp ℝ 1 μ)).equalizer (hcont θ) (hcont η) he
    have : IsProbabilityMeasure θ.val := θ.property.1
    have : IsProbabilityMeasure η.val := η.property.1
    have : θ.val.Regular := θ.property.2.1
    have : η.val.Regular := η.property.2.1
    apply Subtype.ext
    apply radon_square_ext
    intro A B hA hB
    rw [Set.prod_eq, ← measureReal_eq_measureReal_iff, ← hrect θ A B hA hB,
      ← hrect η A B hA hB, hJ]
  refine (mk_le_of_injective hinj).trans ?_
  rw [mk_arrow, lift_id, lift_id, mk_nat]
  exact (power_le_power_right mk_separable_le).trans_eq continuum_power_aleph0

variable [T2Space X]

/-- Dales–Plebanek, §11.9.8, countable-type upper bound, after summing
over pairs of countable-type marginals. This counts all such laws,
without imposing homogeneity or mutual singularity. -/
theorem countableSquare_le_continuum
    (hX : #{μ : Measure X // IsProbabilityMeasure μ ∧ μ.Regular} ≤ 𝔠) :
    #{θ : Measure (X × X) // IsProbabilityMeasure θ ∧ θ.Regular ∧
      SecondCountableTopology (Lp ℝ 1 θ)} ≤ 𝔠 := by
  let D := {θ : Measure (X × X) // IsProbabilityMeasure θ ∧ θ.Regular ∧
    SecondCountableTopology (Lp ℝ 1 θ)}
  let M := {μ : Measure X // IsProbabilityMeasure μ ∧ μ.Regular ∧
    SecondCountableTopology (Lp ℝ 1 μ)}
  let forget : M → {μ : Measure X // IsProbabilityMeasure μ ∧ μ.Regular} :=
    fun μ => ⟨μ.val, μ.property.1, μ.property.2.1⟩
  have hM : #M ≤ 𝔠 := (mk_le_of_injective (f := forget)
    (fun _ _ e => Subtype.ext (by have h := congrArg Subtype.val e; exact h))).trans hX
  let marginal (θ : D) (p : X × X → X) (hp : Continuous p) : M := by
    have : IsProbabilityMeasure θ.val := θ.property.1
    have : θ.val.Regular := θ.property.2.1
    have : SecondCountableTopology (Lp ℝ 1 θ.val) := θ.property.2.2
    have : (θ.val.map p).InnerRegularCompactLTTop :=
      Measure.InnerRegularCompactLTTop.map_of_continuous hp
    exact ⟨θ.val.map p, (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr
      θ.property.1, inferInstance,
      secondCountableLp_marginal (θ := θ.val) (p := p) ⟨hp.measurable, rfl⟩⟩
  let F : D → M × M := fun θ =>
    (marginal θ Prod.fst continuous_fst, marginal θ Prod.snd continuous_snd)
  have hf (b : M × M) : #(F ⁻¹' {b}) ≤ 𝔠 := by
    have : IsProbabilityMeasure b.1.val := b.1.property.1
    have : SecondCountableTopology (Lp ℝ 1 b.1.val) := b.1.property.2.2
    have : SecondCountableTopology (Lp ℝ 1 b.2.val) := b.2.property.2.2
    let g : (F ⁻¹' {b}) → {θ : Measure (X × X) // IsProbabilityMeasure θ ∧ θ.Regular ∧
        θ.map Prod.fst = b.1.val ∧ θ.map Prod.snd = b.2.val} := fun z =>
      ⟨z.val.val, z.val.property.1, z.val.property.2.1,
        congrArg (fun c : M × M => c.1.val) (show F z.val = b from z.property),
        congrArg (fun c : M × M => c.2.val) (show F z.val = b from z.property)⟩
    have hg : Injective g := by
      intro _ _ e
      have h := congrArg Subtype.val e
      exact Subtype.ext (Subtype.ext h)
    exact (mk_le_of_injective hg).trans (fixedMarginals_le_continuum b.1.val b.2.val)
  have hprod : #(M × M) ≤ 𝔠 := by
    rw [mk_prod, lift_id]
    exact (mul_le_mul' hM hM).trans_eq (mul_eq_self aleph0_le_continuum)
  exact (mk_le_mk_mul_of_mk_preimage_le F hf).trans
    ((mul_le_mul' hprod le_rfl).trans_eq (mul_eq_self aleph0_le_continuum))

end Square

#print axioms secondCountableLp_of_countable_mod_null
#print axioms secondCountableLp_marginal
#print axioms exists_joining_operator
#print axioms radon_square_ext
#print axioms fixedMarginals_le_continuum
#print axioms countableSquare_le_continuum

end
end DP45
