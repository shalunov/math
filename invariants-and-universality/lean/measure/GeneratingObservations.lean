module

public import Concentration
public import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators symmDiff
namespace InvariantsAndUniversality.MeasureGeometry

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option maxHeartbeats 600000

/-- Base events together with the proposed Boolean observation algebra. -/
def observationGenerators (p : S → X) (A : Set (Set S)) : Set (Set S) :=
  A ∪ {C | ∃ B : Set X, MeasurableSet B ∧ C = p ⁻¹' B}

/-- A joined Boolean event is locally an actual test of A after
reading a finite list of base events. -/
def observationLocalAlgebra (p : S → X) (A : Set (Set S)) : Set (Set S) :=
  {C | MeasurableSet C ∧ ∃ F : Finset (Set X), (∀ E ∈ F, MeasurableSet E) ∧
    ∀ x : X, ∃ D ∈ A, ∀ z : S, (∀ E ∈ F, p z ∈ E ↔ x ∈ E) → (z ∈ C ↔ z ∈ D)}

theorem observationLocalAlgebra_isSetAlgebra {A : Set (Set S)}
    (hA : IsSetAlgebra A) (p : S → X) :
    IsSetAlgebra (observationLocalAlgebra p A) := by
  classical
  constructor
  · exact ⟨MeasurableSet.empty,∅,(by simp),fun _ => ⟨∅,hA.empty_mem,by simp⟩⟩
  · intro C hC
    obtain ⟨hC,F,hF,hF'⟩ := hC
    refine ⟨hC.compl,F,hF,fun x => ?_⟩
    obtain ⟨D,hD,hD'⟩ := hF' x
    exact ⟨Dᶜ,hA.compl_mem hD,fun z hz => not_congr (hD' z hz)⟩
  · intro C D hC hD
    obtain ⟨hC,F,hF,hF'⟩ := hC
    obtain ⟨hD,G,hG,hG'⟩ := hD
    refine ⟨hC.union hD,F ∪ G,fun E hE => ?_,fun x => ?_⟩
    · rcases Finset.mem_union.mp hE with he | he
      · exact hF E he
      · exact hG E he
    · obtain ⟨C',hC',hc⟩ := hF' x
      obtain ⟨D',hD',hd⟩ := hG' x
      refine ⟨C' ∪ D',hA.union_mem hC' hD',fun z hz => ?_⟩
      exact or_congr (hc z fun E hE => hz E (Finset.mem_union_left G hE))
        (hd z fun E hE => hz E (Finset.mem_union_right F hE))

theorem observationGenerators_subset_local {p : S → X} (hp : Measurable p)
    {A : Set (Set S)} (hA : IsSetAlgebra A) (hmA : ∀ C ∈ A, MeasurableSet C) :
    observationGenerators p A ⊆ observationLocalAlgebra p A := by
  classical
  rintro C (hC | ⟨B,hB,rfl⟩)
  · exact ⟨hmA C hC,∅,(by simp),fun _ => ⟨C,hC,by simp⟩⟩
  · refine ⟨hp hB,{B},(by simpa),fun x => ?_⟩
    by_cases hx : x ∈ B
    · refine ⟨univ,hA.univ_mem,fun z hz => ?_⟩
      exact iff_of_true ((hz B (Finset.mem_singleton_self B)).mpr hx) trivial
    · refine ⟨∅,hA.empty_mem,fun z hz => ?_⟩
      exact iff_of_false ((not_congr (hz B (Finset.mem_singleton_self B))).mpr hx) (by simp)

theorem positivePatch_constant_on_finset (μ : Measure X)
    (F : Finset (Set X)) (hF : ∀ E ∈ F, MeasurableSet E)
    {B : Set X} (hB : MeasurableSet B) (hpB : 0 < μ B) :
    ∃ D ⊆ B, MeasurableSet D ∧ 0 < μ D ∧ ∀ E ∈ F, D ⊆ E ∨ D ⊆ Eᶜ := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨B,Subset.rfl,hB,hpB,by simp⟩
  | @insert E F hEF ih =>
    obtain ⟨D,hDB,hD,hDpos,hcases⟩ := ih (fun E' hE' => hF E' (Finset.mem_insert_of_mem hE'))
    have hE := hF E (Finset.mem_insert_self E F)
    by_cases hpos : 0 < μ (D ∩ E)
    · refine ⟨D ∩ E,inter_subset_left.trans hDB,hD.inter hE,hpos,fun U hU => ?_⟩
      rcases Finset.mem_insert.mp hU with rfl | hU
      · exact Or.inl inter_subset_right
      · exact (hcases U hU).imp (inter_subset_left.trans) (inter_subset_left.trans)
    · have hz : μ (D ∩ E) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hpos)
      have hc : 0 < μ (D ∩ Eᶜ) := by
        by_contra hn
        have hz' : μ (D ∩ Eᶜ) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hn)
        have heq : D = (D ∩ E) ∪ (D ∩ Eᶜ) := by
          rw [← inter_union_distrib_left,union_compl_self,inter_univ]
        exact hDpos.ne' (by rw [heq]; exact measure_union_null hz hz')
      refine ⟨D ∩ Eᶜ,inter_subset_left.trans hDB,hD.inter hE.compl,hc,fun U hU => ?_⟩
      rcases Finset.mem_insert.mp hU with rfl | hU
      · exact Or.inr inter_subset_right
      · exact (hcases U hU).imp (inter_subset_left.trans) (inter_subset_left.trans)

/-- A test patch sees rank at least n on a positive subpatch. Its
witnesses need not be a covering partition: the unused complement
can always be appended to the finite list. -/
def RankObservedOn (P : Y → Measure S) (p : S → X) (μ : Measure X)
    (A : Set (Set S)) (B : Set X) (n : ℕ) : Prop :=
  ∃ D ⊆ B, MeasurableSet D ∧ 0 < μ D ∧
    ∃ C : Fin n → Set S, (∀ i, C i ∈ A) ∧ Pairwise (Function.onFun Disjoint C) ∧
      ∀ i, ∃ ρ, PartialAvailableRow P p μ D ρ ∧ ρ (C i)ᶜ = 0

theorem RankObservedOn.mono {P : Y → Measure S} {p : S → X} {μ : Measure X}
    {A A' : Set (Set S)} {B : Set X} {n : ℕ} (h : RankObservedOn P p μ A B n)
    (hle : A ⊆ A') : RankObservedOn P p μ A' B n := by
  obtain ⟨D,hD,hmD,hpos,C,hC,hdis,hrow⟩ := h
  exact ⟨D,hD,hmD,hpos,C,fun i => hle (hC i),hdis,hrow⟩

theorem finitePartialRows_full_controller (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)]
    [Nonempty Y] {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {n : ℕ} (hn : 0 < n) {B : Set X} (hB : MeasurableSet B)
    (ρ : Fin n → Measure S) (hρ : ∀ i, PartialAvailableRow P p μ B (ρ i)) :
    ∃ y, Measure.sum ρ ≤ (n : ℝ≥0∞) • P y := by
  let τ := Measure.sum ρ
  let c : ℝ≥0∞ := n
  have hc0 : c ≠ 0 := by change (n : ℝ≥0∞) ≠ 0; exact_mod_cast hn.ne'
  have hct : c ≠ ∞ := ENNReal.natCast_ne_top n
  have hc : c⁻¹ * c = 1 := ENNReal.inv_mul_cancel hc0 hct
  have hmap : τ.map p = c • μ.restrict B := by
    rw [show τ = Measure.sum ρ from rfl,Measure.map_sum hp.aemeasurable]
    simp_rw [fun i => (hρ i).2]
    rw [Measure.sum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul ℝ≥0∞ n (μ.restrict B)).symm
  let κ := c⁻¹ • τ
  have hκ : κ.map p = μ.restrict B := by
    rw [show κ = c⁻¹ • τ from rfl,Measure.map_smul _ hp.aemeasurable,hmap,smul_smul,hc,one_smul]
  let e := (P (Classical.choice ‹Nonempty Y›)).restrict (p ⁻¹' Bᶜ)
  have he : e.map p = μ.restrict Bᶜ := by
    rw [show e = (P (Classical.choice ‹Nonempty Y›)).restrict (p ⁻¹' Bᶜ) from rfl,
      ← Measure.restrict_map hp hB.compl,hP]
  have hμα : (κ + e).map p = μ := by
    rw [Measure.map_add _ _ hp,hκ,he,Measure.restrict_add_restrict_compl hB]
  have hκband : CountablyGeneratedAC P κ := by
    apply (CountablyGeneratedAC.sum (fun i => (hρ i).1)).trans_ac
    intro E hE
    change (c⁻¹ • τ) E = 0
    simp only [Measure.smul_apply,smul_eq_mul]
    rw [show τ E = 0 from hE,mul_zero]
  have heband : CountablyGeneratedAC P e :=
    (CountablyGeneratedAC.generator P _).mono Measure.restrict_le_self
  let : IsFiniteMeasure (κ+e) := measure_solidHull_finite hp hμα.le
  obtain ⟨y,hy⟩ := hFull (κ+e) (hκband.add heband) hμα
  refine ⟨y,?_⟩
  have hτκ : τ = c • κ := by rw [show κ = c⁻¹ • τ from rfl,smul_smul,mul_comm,hc,one_smul]
  rw [show Measure.sum ρ = τ from rfl,hτκ,hy]
  intro E
  simp only [Measure.smul_apply,smul_eq_mul,Measure.add_apply]
  gcongr
  exact le_self_add

#print axioms finitePartialRows_full_controller


/-- Remove one raw bad set. Its total mass under the finitely many
rows bounds the measure of the base lost from the common live patch. -/
theorem finitePartialRows_trim (P : Y → Measure S)
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    {n : ℕ} {B : Set X} (hB : MeasurableSet B)
    (ρ : Fin n → Measure S) (hρ : ∀ i, PartialAvailableRow P p μ B (ρ i))
    {G : Set S} (hG : MeasurableSet G) (hbudget : Measure.sum ρ Gᶜ < μ B) :
    ∃ D ⊆ B, MeasurableSet D ∧ 0 < μ D ∧
      ∀ E ⊆ D, MeasurableSet E → ∀ i : Fin n,
        ∃ κ, PartialAvailableRow P p μ E κ ∧ κ ≪ ρ i ∧ κ Gᶜ = 0 := by
  let v (i : Fin n) := (ρ i).restrict G
  let W (i : Fin n) := partialRowPatch (v i) p μ
  have hW (i : Fin n) : MeasurableSet (W i) := partialRowPatch_measurable _ _ _
  let D := B ∩ ⋂ i, W i
  have hD : MeasurableSet D := hB.inter (MeasurableSet.iInter hW)
  have hv (i : Fin n) : (v i).map p ≤ μ :=
    (Measure.map_mono Measure.restrict_le_self hp).trans
      ((hρ i).2.le.trans Measure.restrict_le_self)
  have hloss (i : Fin n) : μ (B \ W i) ≤ ρ i Gᶜ := by
    let : IsFiniteMeasure (ρ i) := measure_solidHull_finite hp
      ((hρ i).2.le.trans Measure.restrict_le_self)
    let R := B \ W i
    have hR : MeasurableSet R := hB.diff (hW i)
    have hnull : (v i) (p ⁻¹' R) = 0 := by
      apply marginal_event_supported_on_patch hp μ (hv i) hR
      have h0 : R ∩ W i = ∅ := by
        ext x
        simp only [R,mem_inter_iff,Set.mem_sdiff,notMem_empty,iff_false]
        exact fun h => h.1.2 h.2
      rw [h0,measure_empty]
    have hmap : μ R = ρ i (p ⁻¹' R) := by
      rw [← Measure.map_apply hp hR,(hρ i).2,Measure.restrict_apply hR]
      exact congrArg μ (inter_eq_left.mpr sdiff_subset).symm
    rw [hmap]
    rw [show v i = (ρ i).restrict G from rfl, Measure.restrict_apply' hG] at hnull
    have hsplit : p ⁻¹' R ⊆ (p ⁻¹' R ∩ G) ∪ Gᶜ := by
      intro s hs
      by_cases he : s ∈ G
      · exact Or.inl ⟨hs,he⟩
      · exact Or.inr he
    exact (measure_mono hsplit).trans ((measure_union_le _ _).trans_eq (by rw [hnull,zero_add]))
  have hmiss : μ (B \ D) ≤ Measure.sum ρ Gᶜ := by
    have heq : B \ D = ⋃ i, B \ W i := by
      ext x
      constructor
      · intro hx
        have hbad : ¬ ∀ i : Fin n, x ∈ W i := fun h => hx.2 ⟨hx.1,mem_iInter.mpr h⟩
        obtain ⟨i,hi⟩ := not_forall.mp hbad
        exact mem_iUnion.mpr ⟨i,hx.1,hi⟩
      · intro hx
        obtain ⟨i,hxi⟩ := mem_iUnion.mp hx
        exact ⟨hxi.1,fun h => hxi.2 (mem_iInter.mp h.2 i)⟩
    rw [heq,Measure.sum_apply _ hG.compl]
    exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hloss)
  have hpD : 0 < μ D := by
    by_contra h
    have hz : μ D = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h)
    have hle : μ B ≤ μ (B \ D) := by
      have heq : B = (B \ D) ∪ D := by
        ext x
        simp only [Set.mem_sdiff,mem_union]
        exact ⟨fun hx => by by_cases hh : x ∈ D; exact Or.inr hh; exact Or.inl ⟨hx,hh⟩,
          fun hx => hx.elim (fun h => h.1) (fun h => h.1)⟩
      calc
        μ B = μ ((B \ D) ∪ D) := congrArg μ heq
        _ ≤ μ (B \ D) + μ D := measure_union_le _ _
        _ = μ (B \ D) := by rw [hz,add_zero]
    exact (not_lt_of_ge (hle.trans hmiss)) hbudget
  refine ⟨D,inter_subset_left,hD,hpD,fun E hED hE i => ?_⟩
  let : IsFiniteMeasure (ρ i) := measure_solidHull_finite hp
    ((hρ i).2.le.trans Measure.restrict_le_self)
  let r := normalizedPartialRow (v i) p μ
  let κ := r.restrict (p ⁻¹' E)
  have hkac : κ ≪ v i := (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
    (normalizedPartialRow_absolutelyContinuous _ _ _)
  have hρac : κ ≪ ρ i := hkac.trans Measure.restrict_le_self.absolutelyContinuous
  have hmap : κ.map p = μ.restrict E := by
    have hEW : E ⊆ W i := fun x hx => (mem_iInter.mp (hED hx).2) i
    change (r.restrict (p ⁻¹' E)).map p = _
    rw [← Measure.restrict_map hp hE,normalizedPartialRow_map hp (hv i),
      Measure.restrict_restrict hE,inter_eq_left.mpr hEW]
  refine ⟨κ,⟨(hρ i).1.trans_ac hρac,hmap⟩,hρac,hkac ?_⟩
  rw [show v i = (ρ i).restrict G from rfl,Measure.restrict_apply hG.compl,compl_inter_self,measure_empty]

#print axioms finitePartialRows_trim


/-- Every such finite-rank witness can be approximated under a single
physical lift, then read on a base patch where the Boolean tests are constant. -/
theorem rankObservedOn_of_dense_joined_observations
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {A : Set (Set S)} (hA : IsSetAlgebra A)
    (hDense : ∀ y C, MeasurableSet C → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ Q ∈ observationLocalAlgebra p A, P y (Q ∆ C) < ε)
    {B : Set X} {n : ℕ}
    (h : RankObservedOn P p μ {C | MeasurableSet C} B n) :
    RankObservedOn P p μ A B n := by
  classical
  obtain ⟨D,hDB,hD,hDpos,C,hC,hcd,hrow⟩ := h
  by_cases hn : n = 0
  · subst n
    exact ⟨D,hDB,hD,hDpos,C,(fun i => Fin.elim0 i),(fun i => Fin.elim0 i),(fun i => Fin.elim0 i)⟩
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  choose ρ hρ hρC using hrow
  obtain ⟨y,hy⟩ := finitePartialRows_full_controller P hp μ hP hFull hnpos hD ρ hρ
  let τ := Measure.sum ρ
  obtain ⟨ε,hε,hεsum⟩ := ENNReal.exists_pos_sum_of_countable' hDpos.ne' (Fin n)
  have hApprox (i : Fin n) : ∃ Q ∈ observationLocalAlgebra p A, τ (Q ∆ C i) < ε i := by
    obtain ⟨b,hb,hbs⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable (ε := ε i)
      (hε i).ne' (fun _ : Unit => (n : ℝ≥0∞)) (fun _ => ENNReal.natCast_ne_top _)
    have hbpos : 0 < (b () : ℝ≥0∞) := ENNReal.coe_pos.mpr (hb ())
    have hbnd : (n : ℝ≥0∞) * b () < ε i := by
      simpa using hbs
    obtain ⟨Q,hQ,herr⟩ := hDense y (C i) (hC i) (b ()) hbpos
    refine ⟨Q,hQ,lt_of_le_of_lt (hy (Q ∆ C i)) ?_⟩
    rw [Measure.smul_apply,smul_eq_mul]
    apply lt_of_le_of_lt _ hbnd
    gcongr
  choose Q hQ hErr using hApprox
  let G := (⋃ i, Q i ∆ C i)ᶜ
  have hG : MeasurableSet G := (MeasurableSet.iUnion (fun i => (hQ i).1.symmDiff (hC i))).compl
  have hbudget : τ Gᶜ < μ D := by
    change τ (⋃ i,Q i ∆ C i)ᶜᶜ < _
    rw [compl_compl]
    exact ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (fun i => (hErr i).le))).trans_lt hεsum
  have hgood (i : Fin n) (z : S) (hz : z ∈ G) : z ∈ Q i ↔ z ∈ C i := by
    constructor
    · intro hq
      by_contra hc
      exact hz (mem_iUnion.mpr ⟨i,Or.inl ⟨hq,hc⟩⟩)
    · intro hc
      by_contra hq
      exact hz (mem_iUnion.mpr ⟨i,Or.inr ⟨hc,hq⟩⟩)
  obtain ⟨T,hTD,hT,hTpos,hTrim⟩ := finitePartialRows_trim P hp μ hD ρ hρ hG hbudget
  choose F hF hLocal using (fun i => (hQ i).2)
  let U := Finset.univ.biUnion F
  have hU : ∀ E ∈ U, MeasurableSet E := by
    intro E hE
    obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp hE
    exact hF i E hm
  obtain ⟨E,hET,hE,hEpos,hConst⟩ := positivePatch_constant_on_finset μ U hU hT hTpos
  have hEn : E.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he,measure_empty] at hEpos
    exact (lt_irrefl _ hEpos)
  obtain ⟨x,hx⟩ := hEn
  choose K hK hRead using fun i => hLocal i x
  have hRead' (i : Fin n) (z : S) (hz : p z ∈ E) :
      z ∈ Q i ↔ z ∈ K i := by
    apply hRead i z
    intro H hH
    rcases hConst H (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hH⟩) with hh | hh
    · exact iff_of_true (hh hz) (hh hx)
    · exact iff_of_false (hh hz) (hh hx)
  let K' (i : Fin n) := K i \ ⋃ j ∈ (Finset.univ.erase i), K j
  have hA' (i : Fin n) : K' i ∈ A :=
    hA.sdiff_mem (hK i) (hA.biUnion_mem _ (fun j _ => hK j))
  have hd' : Pairwise (Function.onFun Disjoint K') := by
    intro i j hij
    apply disjoint_left.mpr
    intro z hz hw
    exact hz.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨by simp [hij.symm],hw.1⟩⟩)
  refine ⟨E,hET.trans (hTD.trans hDB),hE,hEpos,K',hA',hd',fun i => ?_⟩
  obtain ⟨κ,hκ,hac,hκG⟩ := hTrim E hET hE i
  have hzC : κ (C i)ᶜ = 0 := hac (hρC i)
  have hzE : κ (p ⁻¹' E)ᶜ = 0 := by
    rw [← preimage_compl,← Measure.map_apply hp hE.compl,hκ.2,
      Measure.restrict_apply hE.compl,compl_inter_self,measure_empty]
  refine ⟨κ,hκ,measure_mono_null ?_ (measure_union_null hκG (measure_union_null hzC hzE))⟩
  intro z hz
  by_contra hg
  have hs : z ∈ G ∧ z ∈ C i ∧ p z ∈ E := by
    simpa only [mem_union,mem_compl_iff,not_or,not_not,mem_preimage] using hg
  apply hz
  constructor
  · exact (hRead' i z hs.2.2).mp ((hgood i z hs.1).mpr hs.2.1)
  · intro hw
    obtain ⟨j,hj⟩ := mem_iUnion.mp hw
    obtain ⟨hj',hzj⟩ := mem_iUnion.mp hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj').1
    have hcj : z ∈ C j := (hgood j z hs.1).mp ((hRead' j z hs.2.2).mpr hzj)
    exact disjoint_left.mp (hcd hne.symm) hs.2.1 hcj

#print axioms rankObservedOn_of_dense_joined_observations


/-- Both alternatives of the generating-observations criterion. The
rank tests agree on every measurable base patch and at every level. -/
theorem rankGenerating_observations (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)]
    [Nonempty Y] {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {A : Set (Set S)} (hA : IsSetAlgebra A) (hAm : ∀ C ∈ A, MeasurableSet C)
    (h : ‹MeasurableSpace S› = MeasurableSpace.generateFrom (observationGenerators p A) ∨
      (∀ y C, MeasurableSet C → ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ Q ∈ generateSetAlgebra (observationGenerators p A), P y (Q ∆ C) < ε)) :
    ∀ (B : Set X) (n : ℕ), RankObservedOn P p μ A B n ↔
      RankObservedOn P p μ {C | MeasurableSet C} B n := by
  let A' := generateSetAlgebra (observationGenerators p A)
  have hLocal : A' ⊆ observationLocalAlgebra p A :=
    (observationLocalAlgebra_isSetAlgebra hA p).generateSetAlgebra_subset
      (observationGenerators_subset_local hp hA hAm)
  have hdense (y : Y) (C : Set S) (hC : MeasurableSet C) (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ Q ∈ A', P y (Q ∆ C) < ε := by
    rcases h with he | he
    · have hAE : IsSetAlgebra A' := isSetAlgebra_generateSetAlgebra
      have hgen : ‹MeasurableSpace S› = MeasurableSpace.generateFrom A' :=
        he.trans generateFrom_generateSetAlgebra_eq.symm
      have hcov : ∃ D : Set (Set S), D.Countable ∧ D ⊆ A' ∧ P y (⋃₀ D)ᶜ = 0 := by
        refine ⟨{univ},countable_singleton _,singleton_subset_iff.mpr hAE.univ_mem,?_⟩
        rw [sUnion_singleton,compl_univ,measure_empty]
      exact exists_measure_symmDiff_lt_of_generateFrom_isSetRing hAE.isSetRing hcov hgen hC hε
    · exact he y C hC ε hε
  intro B n
  constructor
  · intro hRank
    exact hRank.mono hAm
  · apply rankObservedOn_of_dense_joined_observations P hp μ hP hFull hA
    intro y C hC ε hε
    obtain ⟨Q,hQ,he⟩ := hdense y C hC ε hε
    exact ⟨Q,hLocal hQ,he⟩

#print axioms rankGenerating_observations


/-- Concentration identifies the physical rank witness with the finite
intersection of ordinary conditional-availability sets. -/
theorem rankObservedOn_iff_activeIntersection
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {A : Set (Set S)} (hAm : ∀ C ∈ A, MeasurableSet C)
    {B : Set X} (hB : MeasurableSet B) (n : ℕ) :
    RankObservedOn P p μ A B n ↔
      ∃ C : Fin n → Set S, (∀ i, C i ∈ A) ∧ Pairwise (Function.onFun Disjoint C) ∧
      ∃ V : Fin n → Set X, (∀ i, ConditionalAvailability P p μ (C i) (V i)) ∧
        0 < μ (B ∩ ⋂ i, V i) := by
  classical
  constructor
  · rintro ⟨D,hDB,hD,hDpos,C,hC,hdis,hrow⟩
    choose V hV using fun i => conditionalAvailability_exists P hp μ hP (hAm _ (hC i))
    refine ⟨C,hC,hdis,V,hV,?_⟩
    have hmiss (i : Fin n) : μ (D \ V i) = 0 := by
      obtain ⟨r,hr,hz⟩ := hrow i
      have hrs := supported_by_base_restriction hp hD hr.2
      have hg := hr.1.restrict_family (hp hD)
      rw [hrs] at hg
      let : IsFiniteMeasure r := measure_solidHull_finite hp
        (hr.2.le.trans Measure.restrict_le_self)
      obtain ⟨y,hy⟩ := generatedComplete_restrictBase P hp μ hP hFull hD r hg hr.2
      have hql : r ≤ P y := hy.symm.trans_le Measure.restrict_le_self
      have hs : r.restrict (C i) = r := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hz)
      have hdom : μ.restrict D ≤ μ.restrict (V i) := calc
        μ.restrict D = r.map p := hr.2.symm
        _ = (r.restrict (C i)).map p := congrArg (Measure.map p) hs.symm
        _ ≤ ((P y).restrict (C i)).map p :=
          Measure.map_mono (Measure.restrict_mono_measure hql _) hp
        _ ≤ μ.restrict (V i) := (hV i).upper y
      have hv := hdom (V i)ᶜ
      rw [Measure.restrict_apply (hV i).measurable.compl,
        Measure.restrict_apply (hV i).measurable.compl,compl_inter_self,measure_empty,inter_comm] at hv
      exact nonpos_iff_eq_zero.mp hv
    have hnull : μ (⋃ i, D \ V i) = 0 := measure_iUnion_null hmiss
    by_contra hn
    have hz : μ (B ∩ ⋂ i, V i) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hn)
    have hsub : D ⊆ (B ∩ ⋂ i, V i) ∪ ⋃ i, D \ V i := by
      intro x hx
      by_cases hv : ∀ i, x ∈ V i
      · exact Or.inl ⟨hDB hx,mem_iInter.mpr hv⟩
      · obtain ⟨i,hi⟩ := not_forall.mp hv
        exact Or.inr (mem_iUnion.mpr ⟨i,hx,hi⟩)
    exact hDpos.ne' (measure_mono_null hsub (measure_union_null hz hnull))
  · rintro ⟨C,hC,hdis,V,hV,hpos⟩
    let E := B ∩ ⋂ i, V i
    have hE : MeasurableSet E := hB.inter (MeasurableSet.iInter (fun i => (hV i).measurable))
    refine ⟨E,inter_subset_left,hE,hpos,C,hC,hdis,fun i => ?_⟩
    obtain ⟨r,hr,hz⟩ := (hV i).realize
    let ρ := r.restrict (p ⁻¹' E)
    have hmap : ρ.map p = μ.restrict E := by
      change (r.restrict (p ⁻¹' E)).map p = _
      rw [← Measure.restrict_map hp hE,hr.2,Measure.restrict_restrict hE,
        inter_eq_left.mpr (fun x hx => mem_iInter.mp hx.2 i)]
    exact ⟨ρ,⟨hr.1.mono Measure.restrict_le_self,hmap⟩,
      ((Measure.restrict_le_self (μ := r)).absolutelyContinuous hz)⟩

/-- An actual representative of the nth essential rank level. It is
tested on all measurable base patches, rather than at chosen points. -/
def ObservationRankLevel (P : Y → Measure S) (p : S → X) (μ : Measure X)
    (A : Set (Set S)) (n : ℕ) (R : Set X) : Prop :=
  MeasurableSet R ∧ ∀ B : Set X, MeasurableSet B →
    (0 < μ (B ∩ R) ↔ RankObservedOn P p μ A B n)

theorem observationRankLevel_exists
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {A : Set (Set S)} (hAm : ∀ C ∈ A, MeasurableSet C) (n : ℕ) :
    ∃ R, ObservationRankLevel P p μ A n R := by
  classical
  let I := {i : (Fin n → Set S) × (Fin n → Set X) //
    (∀ j, i.1 j ∈ A) ∧ Pairwise (Function.onFun Disjoint i.1) ∧
    ∀ j, ConditionalAvailability P p μ (i.1 j) (i.2 j)}
  let V (i : I) := ⋂ j, i.1.2 j
  have hV (i : I) : MeasurableSet (V i) := MeasurableSet.iInter (fun j => (i.2.2.2 j).measurable)
  obtain ⟨J,hJ,hcov⟩ := finiteMeasure_countable_essential_cover μ V hV
  let : Countable J := hJ.to_subtype
  let R := ⋃ j : J, V j.1
  have hR : MeasurableSet R := MeasurableSet.iUnion (fun j => hV j.1)
  refine ⟨R,hR,fun B hB => ?_⟩
  rw [rankObservedOn_iff_activeIntersection P hp μ hP hFull hAm hB n]
  have reduced : (∃ i : I, 0 < μ (B ∩ V i)) ↔
      ∃ C : Fin n → Set S, (∀ i, C i ∈ A) ∧ Pairwise (Function.onFun Disjoint C) ∧
      ∃ V : Fin n → Set X, (∀ i, ConditionalAvailability P p μ (C i) (V i)) ∧
        0 < μ (B ∩ ⋂ i, V i) := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i.1.1,i.2.1,i.2.2.1,i.1.2,i.2.2.2,hi⟩
    · rintro ⟨C,hC,hcd,W,hW,hw⟩
      exact ⟨⟨(C,W),hC,hcd,hW⟩,hw⟩
  rw [← reduced]
  constructor
  · intro h
    have he : ∃ j : J, 0 < μ (B ∩ V j.1) := by
      by_contra hn
      have hz (j : J) : μ (B ∩ V j.1) = 0 :=
        nonpos_iff_eq_zero.mp (le_of_not_gt (fun hj => hn ⟨j,hj⟩))
      have hz' : μ (B ∩ R) = 0 := by
        change μ (B ∩ ⋃ j : J, V j.1) = 0
        rw [inter_iUnion]
        exact measure_iUnion_null hz
      exact h.ne' hz'
    obtain ⟨j,hj⟩ := he
    exact ⟨j.1,hj⟩
  · rintro ⟨i,hi⟩
    by_contra hn
    have hz : μ (B ∩ R) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hn)
    have hsub : B ∩ V i ⊆ (B ∩ R) ∪ (V i \ R) := by
      intro x hx
      by_cases he : x ∈ R
      · exact Or.inl ⟨hx.1,he⟩
      · exact Or.inr ⟨hx.2,he⟩
    exact hi.ne' (measure_mono_null hsub (measure_union_null hz (hcov i)))

/-- Literal equality of the measurable rank levels, with both the
sigma-generating and measure-dense hypotheses. -/
theorem rankGenerating_observations_essential
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {A : Set (Set S)} (hA : IsSetAlgebra A) (hAm : ∀ C ∈ A, MeasurableSet C)
    (h : ‹MeasurableSpace S› = MeasurableSpace.generateFrom (observationGenerators p A) ∨
      (∀ y C, MeasurableSet C → ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ Q ∈ generateSetAlgebra (observationGenerators p A), P y (Q ∆ C) < ε))
    (n : ℕ) :
    ∃ R, ObservationRankLevel P p μ A n R ∧
      ObservationRankLevel P p μ {C | MeasurableSet C} n R := by
  obtain ⟨R,hR⟩ := observationRankLevel_exists P hp μ hP hFull hAm n
  exact ⟨R,hR,hR.1,fun B hB =>
    (hR.2 B hB).trans (rankGenerating_observations P hp μ hP hFull hA hAm h B n)⟩

#print axioms rankObservedOn_iff_activeIntersection
#print axioms observationRankLevel_exists
#print axioms rankGenerating_observations_essential


/-- Actual count of available cells of a fixed finite partition. -/
noncomputable def finiteAvailabilityCount {I : Type*} [Fintype I]
    (V : I → Set X) (x : X) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => x ∈ V i)).card

omit [MeasurableSpace X] in
theorem le_finiteAvailabilityCount_iff {I : Type*} [Fintype I]
    (V : I → Set X) (x : X) (n : ℕ) :
    n ≤ finiteAvailabilityCount V x ↔ ∃ f : Fin n → I, Function.Injective f ∧ ∀ j, x ∈ V (f j) := by
  classical
  let J := Finset.univ.filter (fun i => x ∈ V i)
  have hcard : Fintype.card J = finiteAvailabilityCount V x := by
    rw [Fintype.card_coe]
    rfl
  constructor
  · intro h
    have he : Fintype.card (Fin n) ≤ Fintype.card J := by rwa [Fintype.card_fin,hcard]
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le he
    exact ⟨fun j => (f j).1, Subtype.val_injective.comp f.injective,
      fun j => (Finset.mem_filter.mp (f j).2).2⟩
  · rintro ⟨f,hf,hV⟩
    let g (j : Fin n) : J := ⟨f j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hV j⟩⟩
    have hg : Function.Injective g := fun i j h => hf (congrArg Subtype.val h)
    have h := Fintype.card_le_of_embedding (⟨g,hg⟩ : Fin n ↪ J)
    rwa [Fintype.card_fin,hcard] at h

theorem positive_finiteAvailabilityCount_iff {I : Type*} [Fintype I]
    (μ : Measure X) (B : Set X) (V : I → Set X) (n : ℕ) :
    0 < μ (B ∩ {x | n ≤ finiteAvailabilityCount V x}) ↔
      ∃ f : Fin n → I, Function.Injective f ∧ 0 < μ (B ∩ ⋂ j, V (f j)) := by
  classical
  let J := {f : Fin n → I // Function.Injective f}
  let W (j : J) := B ∩ ⋂ i, V (j.1 i)
  have he : (B ∩ {x | n ≤ finiteAvailabilityCount V x}) = ⋃ j : J, W j := by
    ext x
    constructor
    · intro hx
      obtain ⟨f,hf,hV⟩ := (le_finiteAvailabilityCount_iff V x n).mp hx.2
      exact mem_iUnion.mpr ⟨⟨f,hf⟩,hx.1,mem_iInter.mpr hV⟩
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact ⟨hj.1,(le_finiteAvailabilityCount_iff V x n).mpr ⟨j.1,j.2,mem_iInter.mp hj.2⟩⟩
  rw [he]
  constructor
  · intro h
    by_contra hn
    apply h.ne'
    exact measure_iUnion_null (fun j => nonpos_iff_eq_zero.mp (le_of_not_gt fun hp => hn ⟨j.1,j.2,hp⟩))
  · rintro ⟨f,hf,hpos⟩
    exact hpos.trans_le (measure_mono (subset_iUnion W ⟨f,hf⟩))

omit [MeasurableSpace S] in
/-- Appending the ignored complement turns a disjoint test list into
a genuine finite partition in the same Boolean algebra. -/
theorem observationList_complete {A : Set (Set S)} (hA : IsSetAlgebra A)
    {n : ℕ} (C : Fin n → Set S) (hC : ∀ i, C i ∈ A)
    (hd : Pairwise (Function.onFun Disjoint C)) :
    ∃ T : Option (Fin n) → Set S, (∀ i, T i ∈ A) ∧
      Pairwise (Function.onFun Disjoint T) ∧ (⋃ i, T i) = univ ∧
      ∀ i, T (some i) = C i := by
  classical
  let T : Option (Fin n) → Set S := fun j => match j with
    | none => (⋃ i, C i)ᶜ
    | some i => C i
  refine ⟨T,fun i => ?_,?_,?_,fun _ => rfl⟩
  · cases i with
    | none =>
      apply hA.compl_mem
      simpa using hA.biUnion_mem Finset.univ (fun i _ => hC i)
    | some i => exact hC i
  · intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some j => exact disjoint_left.mpr fun z hz hj => hz (mem_iUnion.mpr ⟨j,hj⟩)
    | some i =>
      cases j with
      | none => exact disjoint_left.mpr fun z hz hj => hj (mem_iUnion.mpr ⟨i,hz⟩)
      | some j => exact hd (fun h => hij (congrArg some h))
  · apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ ⋃ i, C i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨some i,hi⟩
    · exact mem_iUnion.mpr ⟨none,hz⟩

#print axioms positive_finiteAvailabilityCount_iff
#print axioms observationList_complete


/-- Even if density is stated for the entire generated sigma-algebra,
its finite Boolean algebra is dense as well, for each finite test law. -/
theorem booleanApprox_of_generatedApprox (G : Set (Set S))
    (hG : ∀ C ∈ G, MeasurableSet C)
    (ρ : Measure S) [IsFiniteMeasure ρ] {C : Set S} {ε : ℝ≥0∞} (hε : 0 < ε)
    (h : ∀ δ : ℝ≥0∞, 0 < δ → ∃ D,
      MeasurableSet[MeasurableSpace.generateFrom G] D ∧ ρ (D ∆ C) < δ) :
    ∃ Q ∈ generateSetAlgebra G, ρ (Q ∆ C) < ε := by
  let mS := ‹MeasurableSpace S›
  let m := MeasurableSpace.generateFrom G
  let A := generateSetAlgebra G
  have hA : IsSetAlgebra A := isSetAlgebra_generateSetAlgebra
  have hgen : m = MeasurableSpace.generateFrom A := generateFrom_generateSetAlgebra_eq.symm
  have hm : m ≤ mS := MeasurableSpace.generateFrom_le (m := mS) hG
  let ν : @Measure S m := ρ.trim hm
  have hcov : ∃ V : Set (Set S), V.Countable ∧ V ⊆ A ∧ ν (⋃₀ V)ᶜ = 0 := by
    refine ⟨{univ},countable_singleton _,singleton_subset_iff.mpr hA.univ_mem,?_⟩
    rw [sUnion_singleton,compl_univ,measure_empty]
  have hhalf : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨D,hD,herr⟩ := h (ε/2) hhalf
  obtain ⟨Q,hQ,hq⟩ := @exists_measure_symmDiff_lt_of_generateFrom_isSetRing S m ν
    inferInstance A hA.isSetRing hcov hgen D hD (ε/2) hhalf
  have hQm : MeasurableSet[m] Q := by
    rw [hgen]
    exact MeasurableSpace.measurableSet_generateFrom hQ
  have hq' : ρ (Q ∆ D) < ε / 2 := by
    change ρ.trim hm (Q ∆ D) < ε / 2 at hq
    rwa [trim_measurableSet_eq hm (hQm.symmDiff hD)] at hq
  refine ⟨Q,hQ,?_⟩
  exact (measure_symmDiff_le Q D C).trans_lt
    ((ENNReal.add_lt_add hq' herr).trans_eq (ENNReal.add_halves ε))

/-- Exact common essential rank, allowing density to be asserted for
any class in the generated sigma-algebra for every lift. -/
theorem rankGenerating_observations_literal
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {A : Set (Set S)} (hA : IsSetAlgebra A) (hAm : ∀ C ∈ A, MeasurableSet C)
    (h : ‹MeasurableSpace S› = MeasurableSpace.generateFrom (observationGenerators p A) ∨
      (∀ y C, MeasurableSet C → ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ Q, MeasurableSet[MeasurableSpace.generateFrom (observationGenerators p A)] Q ∧
          P y (Q ∆ C) < ε))
    (n : ℕ) :
    ∃ R, ObservationRankLevel P p μ A n R ∧
      ObservationRankLevel P p μ {C | MeasurableSet C} n R := by
  apply rankGenerating_observations_essential P hp μ hP hFull hA hAm _ n
  rcases h with hg | hd
  · exact Or.inl hg
  · apply Or.inr
    intro y C hC ε hε
    have hm : ∀ D ∈ observationGenerators p A, MeasurableSet D := by
      intro D hD
      rcases hD with hD | ⟨E,hE,rfl⟩
      · exact hAm D hD
      · exact hp hE
    exact booleanApprox_of_generatedApprox (observationGenerators p A) hm (P y) hε (hd y C hC)

#print axioms rankGenerating_observations_literal

end InvariantsAndUniversality.MeasureGeometry
