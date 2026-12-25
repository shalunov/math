import MeasureGeometry
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

/-!
# The Radon joining in §11.9.8

Source/iu-viii-main-maharam.tex lines 55–57 and the construction it cites
in Source/Least-Supports.tex lines 38–48, shalunov/math at
6719071f005f8d9ae67db861c070d963ec04c29b.

Here L sends each indicator of A to the indicator of T A. For a finite
family of tests, p picks a representative from each common cell. Thus
the finite pairing is the integral of F(p(y), y) against μ. The limit is
taken over finite families ordered by inclusion. Null exceptions are
used only for finitely many tests at a time.
-/

open MeasureTheory Set Function Filter Topology CompactlySupportedContinuousMap
open InvariantsAndUniversality.MeasureGeometry
open scoped ENNReal CompactlySupported
namespace DP45
noncomputable section

section Events
variable {H : Type} [MeasurableSpace H] (μ : Measure H) [IsProbabilityMeasure μ]
    (T : Set H → Set H)
    (hT : ∀ A, MeasurableSet A → MeasurableSet (T A))
    (hp : ∀ A, MeasurableSet A → μ (T A) = μ A)
    (hi : ∀ A B, MeasurableSet A → MeasurableSet B → T (A ∩ B) =ᵐ[μ] T A ∩ T B)

include hT hp hi
private theorem transform_compl (A : Set H) (hA : MeasurableSet A) :
    T Aᶜ =ᵐ[μ] (T A)ᶜ := by
  apply ae_eq_of_ae_subset_of_measure_ge _ _ (hT _ hA.compl).nullMeasurableSet (measure_ne_top _ _)
  · rw [ae_le_set, sdiff_compl, ← measure_congr (hi _ _ hA.compl hA),
      hp _ (hA.compl.inter hA), compl_inter_self, measure_empty]
  · rw [hp _ hA.compl, measure_compl hA (measure_ne_top _ _),
      measure_compl (hT _ hA) (measure_ne_top _ _), hp _ hA]

private theorem transform_inter {ι : Type} (A B : ι → Set H)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, T (A i) =ᵐ[μ] B i) (s : Finset ι) :
    T (⋂ i ∈ (s : Set ι), A i) =ᵐ[μ] ⋂ i ∈ (s : Set ι), B i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, biInter_empty, biInter_empty]
    exact (ae_eq_univ_iff_measure_eq (hT _ .univ).nullMeasurableSet).mpr (hp _ .univ)
  | @insert a s _ ih =>
    rw [Finset.coe_insert, biInter_insert, biInter_insert]
    exact (hi _ _ (hA a) (MeasurableSet.biInter s.countable_toSet (fun i _ => hA i))).trans
      (ae_eq_set_inter (hB a) ih)

private theorem transform_cells {ι : Type} [Fintype ι] (A : ι → Set H)
    (hA : ∀ i, MeasurableSet (A i)) (r : ι → Prop) :
    MeasurableSet {y | (fun i => y ∈ T (A i)) = r} ∧
    μ {y | (fun i => y ∈ T (A i)) = r} = μ {x | (fun i => x ∈ A i) = r} := by
  classical
  let P (U : ι → Set H) (i : ι) := if r i then U i else (U i)ᶜ
  have hP (U : ι → Set H) (h : ∀ i, MeasurableSet (U i)) (i : ι) : MeasurableSet (P U i) := by
    unfold P
    split
    · exact h i
    · exact (h i).compl
  have e (U : ι → Set H) : {x | (fun i => x ∈ U i) = r} =
      ⋂ i ∈ ((Finset.univ : Finset ι) : Set ι), P U i := by
    ext x
    simp only [mem_ofPred_eq, funext_iff, mem_iInter, Finset.mem_coe,
      Finset.mem_univ, forall_true_left]
    apply forall_congr'
    intro i
    by_cases h : r i <;> simp [P, h]
  let B i := T (A i)
  have hB (i : ι) : T (P A i) =ᵐ[μ] P B i := by
    unfold P B
    split
    · exact EventuallyEq.rfl
    · exact transform_compl μ T hT hp hi _ (hA i)
  change MeasurableSet {y | (fun i => y ∈ B i) = r} ∧
    μ {y | (fun i => y ∈ B i) = r} = μ {x | (fun i => x ∈ A i) = r}
  rw [e B, e A]
  exact ⟨MeasurableSet.biInter Finset.univ.countable_toSet
    (fun i _ => hP B (fun j => hT _ (hA j)) i),
    (measure_congr (transform_inter μ T hT hp hi _ _ (hP A hA) hB Finset.univ)).symm.trans
      (hp _ (MeasurableSet.biInter Finset.univ.countable_toSet (fun i _ => hP A hA i)))⟩

/-- On any finite family of Borel tests, choose a representative from
each common cell. With the second coordinate fixed this realizes exactly
the pairing with the transformed indicator of every tested event. -/
private theorem cell_representatives [TopologicalSpace H] [BorelSpace H]
    [MeasurableSpace (H × H)] [BorelSpace (H × H)]
    (s : Finset {A : Set H // MeasurableSet A}) :
    ∃ p : H → H, Measurable (fun y => (p y, y)) ∧
      ∀ A ∈ s, (p ⁻¹' A.val) =ᵐ[μ] T A.val := by
  classical
  have : Nonempty H := nonempty_of_isProbabilityMeasure μ
  let A (i : s) := i.val.val
  let a : H → s → Prop := fun x i => x ∈ A i
  let b : H → s → Prop := fun y i => y ∈ T (A i)
  let p := invFun a ∘ b
  have cell (r : s → Prop) : MeasurableSet {y | b y = r} ∧
      μ {y | b y = r} = μ {x | a x = r} :=
    transform_cells μ T hT hp hi A (fun i => i.val.property) r
  refine ⟨p, ?_, ?_⟩
  · intro U hU
    have e : (fun y => (p y, y)) ⁻¹' U =
        ⋃ r : s → Prop, {y | b y = r} ∩ ((fun y => (invFun a r, y)) ⁻¹' U) := by
      ext y
      simp [p]
    rw [e]
    exact MeasurableSet.iUnion fun r =>
      (cell r).1.inter ((continuous_const.prodMk continuous_id).measurable hU)
  · have hgood : ∀ᵐ y ∂μ, ∀ r : s → Prop, b y = r → r ∈ range a := by
      apply ae_all_iff.mpr
      intro r
      by_cases hr : r ∈ range a
      · exact Eventually.of_forall (fun _ _ => hr)
      have he : {x | a x = r} = ∅ := eq_empty_of_forall_notMem fun x hx => hr ⟨x, hx⟩
      have hz : μ {y | b y = r} = 0 := by rw [(cell r).2, he, measure_empty]
      simpa only [ae_iff, hr, imp_false, not_not] using hz
    intro U hU
    filter_upwards [hgood] with y hy
    exact congrFun (invFun_eq (hy (b y) rfl)) (⟨U, hU⟩ : s)

end Events

section Pairing
variable {H : Type} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (H × H)] [BorelSpace (H × H)] [CompactSpace H]
    (μ : Measure H) [IsProbabilityMeasure μ] (T : Set H → Set H)

private abbrev Tests (H : Type) [MeasurableSpace H] :=
  Finset {A : Set H // MeasurableSet A}


/-- The first factors of continuous product sums can be made to
oscillate arbitrarily little on common finite Borel cells. -/
private def oscillationAlgebra (H : Type) [TopologicalSpace H] [CompactSpace H]
    [MeasurableSpace H] : Subalgebra ℝ C(H × H, ℝ) where
  carrier := {f | ∀ ε : ℝ, 0 < ε → ∃ S : Tests H, ∀ x z : H,
    (∀ A ∈ S, x ∈ A.val ↔ z ∈ A.val) → ∀ y : H, dist (f (x,y)) (f (z,y)) ≤ ε}
  zero_mem' := by
    intro ε hε
    exact ⟨∅, fun _ _ _ _ => (dist_self _).trans_le hε.le⟩
  one_mem' := by
    intro ε hε
    exact ⟨∅, fun _ _ _ _ => (dist_self _).trans_le hε.le⟩
  algebraMap_mem' := by
    intro c ε hε
    exact ⟨∅, fun _ _ _ _ => (dist_self _).trans_le hε.le⟩
  add_mem' := by
    classical
    intro f g hf hg ε hε
    obtain ⟨S, hS⟩ := hf (ε/2) (half_pos hε)
    obtain ⟨T, hT⟩ := hg (ε/2) (half_pos hε)
    refine ⟨S ∪ T, ?_⟩
    intro x z h y
    have h₁ := hS x z (fun A hA => h A (Finset.mem_union_left T hA)) y
    have h₂ := hT x z (fun A hA => h A (Finset.mem_union_right S hA)) y
    exact (dist_add_add_le_of_le h₁ h₂).trans_eq (add_halves _)
  mul_mem' := by
    classical
    intro f g hf hg ε hε
    let δ := ε / (‖f‖ + ‖g‖ + 1)
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨S, hS⟩ := hf δ hδ
    obtain ⟨T, hT⟩ := hg δ hδ
    refine ⟨S ∪ T, ?_⟩
    intro x z h y
    have h₁ := hS x z (fun A hA => h A (Finset.mem_union_left T hA)) y
    have h₂ := hT x z (fun A hA => h A (Finset.mem_union_right S hA)) y
    rw [dist_eq_norm] at h₁ h₂
    let a := (x,y)
    let b := (z,y)
    change dist (f a * g a) (f b * g b) ≤ ε
    rw [dist_eq_norm, show f a * g a - f b * g b =
      (f a - f b) * g a + f b * (g a - g b) by ring]
    calc
      _ ≤ ‖(f a - f b) * g a‖ + ‖f b * (g a - g b)‖ := norm_add_le _ _
      _ ≤ δ * ‖g‖ + ‖f‖ * δ := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul h₁ (g.norm_coe_le_norm a) (norm_nonneg _) hδ.le)
          (mul_le_mul (f.norm_coe_le_norm b) h₂ (norm_nonneg _) (norm_nonneg _))
      _ ≤ ε := by
        have e : δ * (‖f‖ + ‖g‖ + 1) = ε := div_mul_cancel₀ _ (by positivity)
        linarith

omit [MeasurableSpace (H × H)] [BorelSpace (H × H)] in
private theorem first_mem_oscillation (f : C(H, ℝ)) :
    (⟨fun z => f z.1, f.continuous.comp continuous_fst⟩ : C(H × H, ℝ)) ∈
      oscillationAlgebra H := by
  classical
  intro ε hε
  let U (x : H) := f ⁻¹' Metric.ball (f x) (ε / 2)
  have ho (x : H) : IsOpen (U x) := Metric.isOpen_ball.preimage f.continuous
  have hcover : (univ : Set H) ⊆ ⋃ x, U x :=
    fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hε)⟩
  obtain ⟨K, hK⟩ := isCompact_univ.elim_finite_subcover U ho hcover
  let E (x : H) : {A : Set H // MeasurableSet A} := ⟨U x, (ho x).measurableSet⟩
  refine ⟨K.image E, ?_⟩
  intro x z h _
  obtain ⟨a, ha, hx⟩ := mem_iUnion₂.mp (hK (mem_univ x))
  have hz : z ∈ U a := (h _ (Finset.mem_image_of_mem E ha)).mp hx
  have h₁ : dist (f x) (f a) < ε / 2 := hx
  have h₂ : dist (f z) (f a) < ε / 2 := hz
  exact (dist_triangle_right (f x) (f z) (f a)).trans
    ((add_le_add h₁.le h₂.le).trans_eq (add_halves _))

omit [MeasurableSpace (H × H)] [BorelSpace (H × H)] in
private theorem oscillation_separates [T2Space H] :
    (oscillationAlgebra H).SeparatesPoints := by
  intro x z hxz
  by_cases h : x.1 = z.1
  · have h₂ : x.2 ≠ z.2 := fun e => hxz (Prod.ext h e)
    obtain ⟨g,h₀,h₁,_⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_singleton isClosed_singleton (disjoint_singleton.mpr h₂)
    let G : C(H × H, ℝ) := ⟨fun a => g a.2, g.continuous.comp continuous_snd⟩
    have hG : G ∈ oscillationAlgebra H := by
      intro ε hε
      exact ⟨∅, fun _ _ _ _ => (dist_self _).trans_le hε.le⟩
    refine ⟨_, ⟨G, hG, rfl⟩, ?_⟩
    change g x.2 ≠ g z.2
    simp [h₀ (mem_singleton _), h₁ (mem_singleton _)]
  · obtain ⟨f,h₀,h₁,_⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_singleton isClosed_singleton (disjoint_singleton.mpr h)
    refine ⟨_, ⟨_, first_mem_oscillation f, rfl⟩, ?_⟩
    change f x.1 ≠ f z.1
    simp [h₀ (mem_singleton _), h₁ (mem_singleton _)]

variable [T2Space H]
variable (p : Tests H → H → H)
    (hm : ∀ s, Measurable (fun y => (p s y, y)))
    (he : ∀ s, ∀ A ∈ s, (p s ⁻¹' A.val) =ᵐ[μ] T A.val)

omit [BorelSpace H] [T2Space H] in
include hm in
private theorem cell_integrable (s : Tests H) (f : C(H × H, ℝ)) :
    Integrable (fun y => f (p s y, y)) μ :=
  ((continuousMapEquiv f).integrable (μ := μ.map (fun y => (p s y, y)))).comp_measurable (hm s)

include hm he in
/-- The small-oscillation estimate for continuous product sums holds
uniformly in y. Stone–Weierstrass extends this estimate to all continuous
tests on the square. -/
private theorem cell_pairing_limit (f : C(H × H, ℝ)) :
    ∃ r : ℝ, Tendsto (fun s => ∫ y, f (p s y, y) ∂μ) atTop (𝓝 r) := by
  classical
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨g, hg, hdistg⟩ := Metric.mem_closure_iff.mp
    (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _
      oscillation_separates f) (ε / 8) (by positivity)
  change g ∈ oscillationAlgebra H at hg
  obtain ⟨S, hS⟩ := hg (ε / 4) (by positivity)
  refine ⟨S, ?_⟩
  intro s hs t ht
  have hagree : ∀ᵐ y ∂μ, ∀ A : S, (p s y ∈ A.val.val) = (p t y ∈ A.val.val) := by
    apply ae_all_iff.mpr
    intro A
    exact (he s A.val (hs A.property)).trans (he t A.val (ht A.property)).symm
  have hdist : ∀ᵐ y ∂μ, ‖f (p s y, y) - f (p t y, y)‖ ≤ ε / 2 := by
    filter_upwards [hagree] with y hy
    have h₁ := (ContinuousMap.dist_apply_le_dist (p s y, y)).trans_lt hdistg
    have h₂ := (ContinuousMap.dist_apply_le_dist (p t y, y)).trans_lt hdistg
    have h₃ := hS (p s y) (p t y) (fun A hA => Iff.of_eq (hy ⟨A,hA⟩)) y
    rw [← dist_eq_norm]
    exact (dist_triangle4_right _ _ (g (p s y,y)) (g (p t y,y))).trans (by linarith)
  rw [dist_eq_norm, ← integral_sub (cell_integrable μ p hm s f) (cell_integrable μ p hm t f)]
  exact (norm_integral_le_of_norm_le_const hdist).trans_lt (by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]
    exact half_lt_self hε)


include he hm in
/-- The pointwise limit of positive cell pairings is positive and
linear. Its Riesz measure agrees on every continuous test. -/
private theorem pairing_riesz :
    ∃ Λ : Measure (H × H), IsProbabilityMeasure Λ ∧ Λ.Regular ∧
      ∀ f : C(H × H, ℝ), Tendsto (fun s => ∫ y, f (p s y, y) ∂μ)
        atTop (𝓝 (∫ z, f z ∂Λ)) := by
  classical
  choose L hL using cell_pairing_limit μ T p hm he
  let J : C_c(H × H, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => L f.toContinuousMap
      map_add' := by
        intro f g
        apply tendsto_nhds_unique (hL (f + g).toContinuousMap)
        refine ((hL f.toContinuousMap).add (hL g.toContinuousMap)).congr' ?_
        exact Eventually.of_forall fun s =>
          (integral_add (cell_integrable μ p hm s f.toContinuousMap)
            (cell_integrable μ p hm s g.toContinuousMap)).symm
      map_smul' := by
        intro c f
        apply tendsto_nhds_unique (hL (c • f).toContinuousMap)
        refine ((hL f.toContinuousMap).const_smul c).congr' ?_
        exact Eventually.of_forall fun s => (integral_smul c (fun y => f (p s y,y))).symm }
  have hj (f : C_c(H × H, ℝ)) (hf : 0 ≤ f) : 0 ≤ J f :=
    ge_of_tendsto' (hL f.toContinuousMap) (fun s => integral_nonneg (fun y => hf (p s y,y)))
  let R := PositiveLinearMap.mk₀ J hj
  let Λ := RealRMK.rieszMeasure R
  have hreg : Λ.Regular := RealRMK.regular_rieszMeasure _
  have hfin : IsFiniteMeasure Λ := ⟨isCompact_univ.measure_lt_top⟩
  have ht (f : C(H × H, ℝ)) : Tendsto (fun s => ∫ y, f (p s y, y) ∂μ)
      atTop (𝓝 (∫ z, f z ∂Λ)) := by
    have heq : (∫ z, f z ∂Λ) = L f := RealRMK.integral_rieszMeasure R (continuousMapEquiv f)
    rw [heq]
    exact hL f
  refine ⟨Λ, ⟨?_⟩, hreg, ht⟩
  have hone := ht (ContinuousMap.const (H × H) (1 : ℝ))
  change Tendsto (fun _ : Tests H => ∫ _ : H, (1 : ℝ) ∂μ)
    atTop (𝓝 (∫ _ : H × H, (1 : ℝ) ∂Λ)) at hone
  have heq := tendsto_nhds_unique hone tendsto_const_nhds
  rw [integral_const, integral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    measureReal_eq_measureReal_iff, measure_univ (μ := μ)] at heq
  exact heq
end Pairing

section Rectangles
variable {H : Type} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    [m₂ : MeasurableSpace (H × H)] [BorelSpace (H × H)] [CompactSpace H] [T2Space H]
    (μ : Measure H) [IsProbabilityMeasure μ] (T : Set H → Set H)
    (hT : ∀ A, MeasurableSet A → MeasurableSet (T A))
    (hp : ∀ A, MeasurableSet A → μ (T A) = μ A)
    (hi : ∀ A B, MeasurableSet A → MeasurableSet B → T (A ∩ B) =ᵐ[μ] T A ∩ T B)

include hT hp hi in
/-- Under continuous majorants the limiting pairing dominates the
prescribed mass of each compact rectangle. -/
private theorem compact_rectangles :
    ∃ Λ : Measure (H × H), IsProbabilityMeasure Λ ∧ Λ.Regular ∧
      ∀ A B : Set H, IsCompact A → IsCompact B → μ (B ∩ T A) ≤ Λ (A ×ˢ B) := by
  classical
  choose p hm he using cell_representatives μ T hT hp hi
  obtain ⟨Λ, hprob, hreg, hlim⟩ := pairing_riesz μ T p hm he
  refine ⟨Λ, hprob, hreg, ?_⟩
  intro A B hA hB
  have hAm := hA.isClosed.measurableSet
  have hBm := hB.isClosed.measurableSet
  have hC := hBm.inter (hT A hAm)
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply (radon_evalCompact_ge_iff_majorants Λ (hA.prod hB) (μ.real (B ∩ T A))).mpr
  intro f hnonneg hmajor
  apply ge_of_tendsto (hlim f)
  let E : {A : Set H // MeasurableSet A} := ⟨A, hAm⟩
  filter_upwards [eventually_ge_atTop ({E} : Tests H)] with s hs
  have hmemb : E ∈ s := hs (Finset.mem_singleton_self E)
  have hm₁ : (∫ y, (B ∩ T A).indicator (fun _ => (1 : ℝ)) y ∂μ) = μ.real (B ∩ T A) := by
    rw [integral_indicator_const _ hC, smul_eq_mul, mul_one]
  rw [← hm₁]
  apply integral_mono_ae ((integrable_const _).indicator hC) (cell_integrable μ p hm s f)
  filter_upwards [he s E hmemb] with y hy
  by_cases h : y ∈ B ∩ T A
  · rw [indicator_of_mem h]
    exact hmajor (p s y, y) ⟨(Iff.of_eq hy).mpr h.2, h.1⟩
  · rw [indicator_of_notMem h]
    exact hnonneg _

variable [μ.Regular]

include hT hp hi in
omit [BorelSpace (H × H)] [CompactSpace H] in
/-- The two compact approximations control the indicator errors in
the marginal L¹ norms. -/
private theorem borel_rectangle_lower (Λ : Measure (H × H))
    (hc : ∀ A B : Set H, IsCompact A → IsCompact B → μ (B ∩ T A) ≤ Λ (A ×ˢ B))
    (A B : Set H) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ (B ∩ T A) ≤ Λ (A ×ˢ B) := by
  have hK (K : Set H) (hKA : K ⊆ A) (hk : IsCompact K) : μ (B ∩ T K) ≤ Λ (A ×ˢ B) := by
    rw [(hB.inter (hT K hk.isClosed.measurableSet)).measure_eq_iSup_isCompact μ]
    refine iSup_le fun L => iSup_le fun hL => iSup_le fun hl => ?_
    calc
      μ L = μ (L ∩ T K) := by rw [inter_eq_self_of_subset_left (hL.trans inter_subset_right)]
      _ ≤ Λ (K ×ˢ L) := hc K L hk hl
      _ ≤ Λ (A ×ˢ B) := measure_mono (prod_mono hKA (hL.trans inter_subset_left))
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨K, hKA, hk, hsmall⟩ :=
    hA.exists_isCompact_sdiff_lt (measure_ne_top μ _) (ENNReal.coe_ne_zero.mpr hε.ne')
  have hk' := hk.isClosed.measurableSet
  have he : μ (T A \ T K) = μ (A \ K) := by
    have h : T (A \ K) =ᵐ[μ] T A \ T K := by
      rw [sdiff_eq, sdiff_eq]
      exact (hi _ _ hA hk'.compl).trans
        (ae_eq_set_inter EventuallyEq.rfl (transform_compl μ T hT hp hi K hk'))
    exact (measure_congr h).symm.trans (hp _ (hA.diff hk'))
  calc
    μ (B ∩ T A) ≤ μ ((B ∩ T K) ∪ (T A \ T K)) := by
      apply measure_mono
      intro y hy
      by_cases hyK : y ∈ T K
      · exact Or.inl ⟨hy.1, hyK⟩
      · exact Or.inr ⟨hy.2, hyK⟩
    _ ≤ μ (B ∩ T K) + μ (T A \ T K) := measure_union_le _ _
    _ ≤ Λ (A ×ˢ B) + ε := by rw [he]; exact add_le_add (hK _ hKA hk) hsmall.le

include hT hp hi in
/-- §11.9.8, lines 55–57. The indicator action of a measure-preserving
Boolean transformation gives a Radon joining on the full Borel square. -/
theorem exists_radon_joining :
    ∃ Λ : Measure (H × H), IsProbabilityMeasure Λ ∧ Λ.Regular ∧
      Λ.map Prod.fst = μ ∧ Λ.map Prod.snd = μ ∧
      ∀ A B : Set H, MeasurableSet A → MeasurableSet B → Λ (A ×ˢ B) = μ (B ∩ T A) := by
  obtain ⟨Λ, hprob, hreg, hc⟩ := compact_rectangles μ T hT hp hi
  have hlow := borel_rectangle_lower μ T hT hp hi Λ hc
  have hf : Measurable (Prod.fst : H × H → H) := continuous_fst.measurable
  have hs : Measurable (Prod.snd : H × H → H) := continuous_snd.measurable
  have hfirst : Λ.map Prod.fst = μ := by
    symm
    apply Measure.eq_of_le_of_measure_univ_eq
    · apply Measure.le_iff.mpr
      intro A hA
      have h := hlow A univ hA .univ
      rwa [univ_inter, hp _ hA, prod_univ, ← Measure.map_apply hf hA] at h
    · rw [Measure.map_apply hf .univ, preimage_univ, measure_univ, measure_univ]
  have hrect (A B : Set H) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      Λ (A ×ˢ B) = μ (B ∩ T A) := by
    apply le_antisymm _ (hlow A B hA hB)
    apply (ENNReal.add_le_add_iff_right (measure_ne_top μ (Bᶜ ∩ T A))).mp
    calc
      Λ (A ×ˢ B) + μ (Bᶜ ∩ T A) ≤ Λ (A ×ˢ B) + Λ (A ×ˢ Bᶜ) :=
        add_le_add le_rfl (hlow _ _ hA hB.compl)
      _ = Λ (Prod.fst ⁻¹' A) := by
        rw [Set.prod_eq, Set.prod_eq, preimage_compl, ← sdiff_eq,
          measure_inter_add_sdiff _ (hs hB)]
      _ = μ (T A) := by rw [← Measure.map_apply hf hA, hfirst, hp _ hA]
      _ = μ (B ∩ T A) + μ (Bᶜ ∩ T A) := by
        rw [inter_comm B, inter_comm Bᶜ, ← sdiff_eq, measure_inter_add_sdiff _ hB]
  refine ⟨Λ, hprob, hreg, hfirst, ?_, hrect⟩
  ext B hB
  have hu : T univ =ᵐ[μ] univ :=
    (ae_eq_univ_iff_measure_eq (hT _ .univ).nullMeasurableSet).mpr (hp _ .univ)
  rw [Measure.map_apply hs hB, ← univ_prod, hrect _ _ .univ hB,
    measure_congr (ae_eq_set_inter (EventuallyEq.rfl (f := B)) hu), inter_univ]

end Rectangles

#print axioms exists_radon_joining
end
end DP45
