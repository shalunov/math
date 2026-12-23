module
public import SharpRepairPhysicalAccount
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Order.Interval.Set.Infinite

public section
open MeasureTheory Set BigOperators
open scoped ENNReal
namespace InvariantsUniversality.Transport.SharpRepair

variable {Z X Y : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]

theorem mass_and_old_carrier_variation_lower
    (P Q : Measure Z) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {E : Set Z} (hE : MeasurableSet E) :
    Q.real univ - P.real univ + 2 * (P.real E - Q.real E) ≤
      (Q.toSignedMeasure-P.toSignedMeasure).totalVariation.real univ := by
  let S := Q.toSignedMeasure - P.toSignedMeasure
  have hE' := S.apply_eq_posPart_real_sub_negPart_real hE
  have hU' := S.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ
  have hf (A : Set Z) (hA : MeasurableSet A) : S A = Q.real A - P.real A := by
    rw [show S = Q.toSignedMeasure - P.toSignedMeasure from rfl,
      _root_.sub_apply,Measure.toSignedMeasure_apply_measurable hA,
      Measure.toSignedMeasure_apply_measurable hA]
  rw [hf _ hE] at hE'
  rw [hf _ MeasurableSet.univ] at hU'
  have hM : S.toJordanDecomposition.negPart.real E ≤
      S.toJordanDecomposition.negPart.real univ := measureReal_mono (subset_univ _)
  have hP := measureReal_nonneg (μ:=S.toJordanDecomposition.posPart) (s:=E)
  change _ ≤ S.totalVariation.real univ
  rw [SignedMeasure.totalVariation,measureReal_add_apply]
  linarith

theorem mass_variation_lower
    (P Q : Measure Z) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    Q.real univ - P.real univ ≤
      (Q.toSignedMeasure-P.toSignedMeasure).totalVariation.real univ := by
  simpa using mass_and_old_carrier_variation_lower P Q (E:=∅) MeasurableSet.empty

def forwardPrefix (n : ℕ) (i : Fin n) : Set (Fin (n+1)) :=
  {j | j ≤ i.castSucc}

def adjacentBackwardCarrier (n : ℕ) (lx : X → Fin (n+1)) (ly : Y → Fin (n+1)) :
    Set (X × Y) :=
  ⋃ i : Fin n, {z | lx z.1 = i.succ ∧ ly z.2 = i.castSucc}

theorem measurable_adjacent_backward {n : ℕ} {lx : X → Fin (n+1)} {ly : Y → Fin (n+1)}
    (hx : Measurable lx) (hy : Measurable ly) :
    MeasurableSet (adjacentBackwardCarrier n lx ly) := by
  apply MeasurableSet.iUnion
  intro i
  exact ((hx.comp measurable_fst) (measurableSet_singleton i.succ)).inter
    ((hy.comp measurable_snd) (measurableSet_singleton i.castSucc))

/-- For a triangular finite rank test, each old adjacent backward slot
retains at most the final missing mass. The two coordinates can carry
arbitrary additional signals. In particular the bound is valid before
projecting maps or plans onto labels. -/
theorem triangular_adjacent_backward_loss
    {n : ℕ} {lx : X → Fin (n+1)} {ly : Y → Fin (n+1)}
    (hx : Measurable lx) (hy : Measurable ly)
    (a : Measure X) (b : Measure Y) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    (Q : Measure (X × Y)) [IsFiniteMeasure Q]
    (hQX : Q.fst ≤ a) (hQY : Q.snd ≤ b)
    (hQ : ∀ᵐ z ∂Q, ly z.2 ≤ lx z.1)
    (hCaps : ∀ i : Fin n, b.real (ly ⁻¹' forwardPrefix n i) ≤
      a.real (lx ⁻¹' forwardPrefix n i)) :
    Q.real (adjacentBackwardCarrier n lx ly) ≤ (n : ℝ) * (1-Q.real univ) := by
  classical
  have hg (i : Fin n) : Q.real {z | lx z.1 = i.succ ∧ ly z.2 = i.castSucc} ≤
      1-Q.real univ := by
    let C : Set (Fin (n+1)) := forwardPrefix n i
    let U : Set (X × Y) := (lx ∘ Prod.fst) ⁻¹' C
    let V : Set (X × Y) := (ly ∘ Prod.snd) ⁻¹' C
    let W : Set (X × Y) := {z | lx z.1 = i.succ ∧ ly z.2 = i.castSucc}
    have hC : MeasurableSet C := (C.toFinite).measurableSet
    have hU : MeasurableSet U := (hx.comp measurable_fst) hC
    have hV : MeasurableSet V := (hy.comp measurable_snd) hC
    have hW : MeasurableSet W := ((hx.comp measurable_fst) (measurableSet_singleton i.succ)).inter
      ((hy.comp measurable_snd) (measurableSet_singleton i.castSucc))
    have hD : Disjoint U W := by
      apply Set.disjoint_left.2
      intro z hz hzw
      change lx z.1 ≤ i.castSucc at hz
      change lx z.1 = i.succ ∧ ly z.2 = i.castSucc at hzw
      rw [hzw.1] at hz
      exact (not_le_of_gt Fin.castSucc_lt_succ) hz
    have hUV : U ≤ᵐ[Q] V := by
      filter_upwards [hQ] with z hz hzu
      exact hz.trans hzu
    have hWV : W ⊆ V := by
      intro z hz
      change ly z.2 ≤ i.castSucc
      exact le_of_eq hz.2
    have hUunion : U ∪ W ≤ᵐ[Q] V := by
      filter_upwards [hUV] with z hz
      exact fun hh => hh.elim hz (fun h => hWV h)
    have hSum : Q.real U + Q.real W ≤ Q.real V := by
      rw [← measureReal_union hD hW]
      exact ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono_ae hUunion)
    have hVmax : Q.real V ≤ b.real (ly ⁻¹' C) := by
      have hV' : Q.real V = Q.snd.real (ly ⁻¹' C) := by
        rw [Measure.real_def,Measure.real_def,Measure.snd_apply (hy hC)]
        rfl
      rw [hV']
      exact ENNReal.toReal_mono (measure_ne_top b _) (hQY _)
    have hUcomp : Q.real Uᶜ ≤ a.real (lx ⁻¹' C)ᶜ := by
      have hh : (Prod.fst ⁻¹' (lx ⁻¹' C)ᶜ : Set (X × Y)) = Uᶜ := rfl
      have hU' : Q.real Uᶜ = Q.fst.real (lx ⁻¹' C)ᶜ := by
        rw [Measure.real_def,Measure.real_def,Measure.fst_apply (hx hC).compl,hh]
      rw [hU']
      exact ENNReal.toReal_mono (measure_ne_top a _) (hQX _)
    have hUL := measureReal_add_measureReal_compl (μ:=Q) hU
    have hAB := measureReal_add_measureReal_compl (μ:=a) (hx hC)
    rw [probReal_univ] at hAB
    have hMatch := hCaps i
    change b.real (ly ⁻¹' C) ≤ a.real (lx ⁻¹' C) at hMatch
    change Q.real W ≤ _
    linarith
  calc
    _ ≤ ∑ i : Fin n, Q.real {z | lx z.1 = i.succ ∧ ly z.2 = i.castSucc} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin n, (1-Q.real univ) := Finset.sum_le_sum (fun i _ => hg i)
    _ = _ := by simp; ring

theorem triangular_frontier_variation
    {n : ℕ} {lx : X → Fin (n+1)} {ly : Y → Fin (n+1)}
    (hx : Measurable lx) (hy : Measurable ly)
    (a : Measure X) (b : Measure Y) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    (P Q : Measure (X × Y)) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hQX : Q.fst ≤ a) (hQY : Q.snd ≤ b)
    (hQ : ∀ᵐ z ∂Q, ly z.2 ≤ lx z.1)
    (hCaps : ∀ i : Fin n, b.real (ly ⁻¹' forwardPrefix n i) ≤
      a.real (lx ⁻¹' forwardPrefix n i))
    (hMass : P.real univ = (n : ℝ) / ((n : ℝ)+1))
    (hOld : ∀ᵐ z ∂P, z ∈ adjacentBackwardCarrier n lx ly) :
    (2*(n : ℝ)+1)*(Q.real univ-P.real univ) ≤
      (Q.toSignedMeasure-P.toSignedMeasure).totalVariation.real univ := by
  let E := adjacentBackwardCarrier n lx ly
  have hm : MeasurableSet E := measurable_adjacent_backward hx hy
  have hEq : P.real E = P.real univ := by
    rw [Measure.real_def,Measure.real_def]
    congr 1
    apply measure_eq_measure_of_null_sdiff (subset_univ _)
    have he : univ \ E = {z | z ∉ E} := by ext z; simp
    rw [he]
    exact ae_iff.1 hOld
  have hG := mass_and_old_carrier_variation_lower P Q hm
  have hL := triangular_adjacent_backward_loss hx hy a b Q hQX hQY hQ hCaps
  change Q.real E ≤ _ at hL
  have hId : ((n : ℝ)+1) * P.real univ = n := by
    rw [hMass]
    field_simp
  rw [hEq] at hG
  nlinarith


section EqualPriorExample
variable {U : Type*} [MeasurableSpace U]

private def rankLayer (n : ℕ) (i : Fin (n+1)) (u : U) : Fin (n+1) × U := (i,u)

private theorem measurable_rankLayer (n : ℕ) (i : Fin (n+1)) :
    Measurable (rankLayer n i : U → Fin (n+1) × U) := measurable_const.prodMk measurable_id

private def backwardLabel (n : ℕ) (i : Fin (n+1)) : Fin (n+1) :=
  Fin.cases 0 Fin.castSucc i

private theorem backwardLabel_succ (n : ℕ) (i : Fin n) : backwardLabel n i.succ = i.castSucc :=
  Fin.cases_succ i

def frontierOldDomain (n : ℕ) : Set (Fin (n+1) × U) := {x | x.1 ≠ 0}

def frontierOldMap (n : ℕ) (x : Fin (n+1) × U) : Fin (n+1) × U :=
  (backwardLabel n x.1,x.2)

theorem measurable_frontierOldDomain (n : ℕ) :
    MeasurableSet (frontierOldDomain (U:=U) n) :=
  measurable_fst (measurableSet_singleton 0).compl

theorem measurable_frontierOldMap (n : ℕ) :
    Measurable (frontierOldMap (U:=U) n) :=
  ((measurable_of_countable (backwardLabel n)).comp measurable_fst).prodMk measurable_snd

private noncomputable def rankWeight (n : ℕ) : ℝ≥0∞ := ((n+1 : ℕ) : ℝ≥0∞)⁻¹

noncomputable def equalRankPrior (n : ℕ) (η : Measure U) : Measure (Fin (n+1) × U) :=
  rankWeight n • Measure.sum (fun i : Fin (n+1) => η.map (rankLayer n i))

theorem equalRankPrior_probability (n : ℕ) (η : Measure U) [IsProbabilityMeasure η] :
    IsProbabilityMeasure (equalRankPrior n η) where
  measure_univ := by
    rw [equalRankPrior,Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp_rw [Measure.map_apply (measurable_rankLayer n _) MeasurableSet.univ,preimage_univ,measure_univ]
    rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,mul_one,rankWeight]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)

noncomputable def frontierOldGraphLaw (n : ℕ) (η : Measure U) :
    Measure ((Fin (n+1) × U) × (Fin (n+1) × U)) :=
  ((equalRankPrior n η).restrict (frontierOldDomain n)).map (fun x => (x,frontierOldMap n x))

private theorem measurable_rankGraph (n : ℕ) :
    Measurable (fun x : Fin (n+1) × U => (x,frontierOldMap n x)) :=
  measurable_id.prodMk (measurable_frontierOldMap n)

private theorem restrict_equalRankPrior (n : ℕ) (η : Measure U) :
    (equalRankPrior n η).restrict (frontierOldDomain n) =
      rankWeight n • Measure.sum (fun i : Fin n => η.map (rankLayer n i.succ)) := by
  apply Measure.ext
  intro A hA
  rw [equalRankPrior,Measure.restrict_smul,Measure.smul_apply,Measure.smul_apply,
    Measure.restrict_sum _ (measurable_frontierOldDomain n),Measure.sum_apply _ hA,
    Measure.sum_apply _ hA,tsum_fintype,tsum_fintype,Fin.sum_univ_succ]
  congr 1
  have hZero : ((η.map (rankLayer n 0)).restrict (frontierOldDomain n)) A = 0 := by
    rw [Measure.restrict_map (measurable_rankLayer n 0) (measurable_frontierOldDomain n)]
    have hE : (rankLayer n 0 : U → _) ⁻¹' frontierOldDomain n = ∅ := by
      ext u; simp [rankLayer,frontierOldDomain]
    simp only [hE,Measure.restrict_empty,Measure.map_zero,Measure.coe_zero,Pi.zero_apply]
  rw [hZero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.restrict_map (measurable_rankLayer n i.succ) (measurable_frontierOldDomain n)]
  have hE : (rankLayer n i.succ : U → _) ⁻¹' frontierOldDomain n = univ := by
    ext u; simp [rankLayer,frontierOldDomain]
  rw [hE,Measure.restrict_univ]

private theorem rank_graph_formula (n : ℕ) (η : Measure U) :
    frontierOldGraphLaw n η =
      rankWeight n • Measure.sum (fun i : Fin n =>
        η.map (fun u => (rankLayer n i.succ u,rankLayer n i.castSucc u))) := by
  rw [frontierOldGraphLaw,restrict_equalRankPrior,Measure.map_smul _ (measurable_rankGraph n).aemeasurable,
    Measure.map_sum (measurable_rankGraph n).aemeasurable]
  congr 2
  funext i
  rw [Measure.map_map (measurable_rankGraph n) (measurable_rankLayer n i.succ)]
  congr 1

theorem frontierOldGraphLaw_marginals (n : ℕ) (η : Measure U) :
    (frontierOldGraphLaw n η).fst ≤ equalRankPrior n η ∧
    (frontierOldGraphLaw n η).snd ≤ equalRankPrior n η := by
  constructor
  · change (((equalRankPrior n η).restrict (frontierOldDomain n)).map
      (fun x => (x,frontierOldMap n x))).map Prod.fst ≤ _
    rw [Measure.map_map measurable_fst (measurable_rankGraph n)]
    change (((equalRankPrior n η).restrict (frontierOldDomain n)).map id) ≤ _
    rw [Measure.map_id]
    exact Measure.restrict_le_self
  · apply Measure.le_iff.2
    intro A hA
    rw [Measure.snd_apply hA,rank_graph_formula,equalRankPrior,Measure.smul_apply,Measure.smul_apply,
      smul_eq_mul,smul_eq_mul,Measure.sum_apply _ (measurable_snd hA),Measure.sum_apply _ hA,
      tsum_fintype,tsum_fintype,Fin.sum_univ_castSucc]
    gcongr
    apply le_add_right
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.map_apply ((measurable_rankLayer n i.succ).prodMk (measurable_rankLayer n i.castSucc))
        (measurable_snd hA),Measure.map_apply (measurable_rankLayer n i.castSucc) hA]
    rfl


theorem frontierOldGraphLaw_mass (n : ℕ) (η : Measure U) [IsProbabilityMeasure η] :
    (frontierOldGraphLaw n η).real univ = (n : ℝ) / ((n : ℝ)+1) := by
  rw [rank_graph_formula,Measure.real_def,Measure.smul_apply,smul_eq_mul,
    Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp_rw [Measure.map_apply ((measurable_rankLayer n _).prodMk (measurable_rankLayer n _))
    MeasurableSet.univ,preimage_univ,measure_univ]
  rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,mul_one,ENNReal.toReal_mul,rankWeight,
    ENNReal.toReal_inv]
  simp only [Nat.cast_succ,ENNReal.toReal_add (by simp : (n : ℝ≥0∞) ≠ ⊤) (by simp : (1 : ℝ≥0∞) ≠ ⊤),
    ENNReal.toReal_natCast,ENNReal.toReal_one,div_eq_mul_inv,mul_comm]

theorem frontierOldGraphLaw_carried [StandardBorelSpace U] (n : ℕ) (η : Measure U)
    (H : U → U → Prop) (hr : ∀ u, H u u) :
    ∀ᵐ z ∂frontierOldGraphLaw n η,
      z.2.1 ≤ z.1.1 ∧ H z.1.2 z.2.2 ∧
      z ∈ adjacentBackwardCarrier n (Prod.fst : Fin (n+1) × U → _) Prod.fst := by
  rw [rank_graph_formula]
  apply Measure.ae_smul_measure
  apply Measure.ae_sum_iff.2
  intro i
  let f := fun u : U => (rankLayer n i.succ u,rankLayer n i.castSucc u)
  have hf : Measurable f := (measurable_rankLayer n i.succ).prodMk (measurable_rankLayer n i.castSucc)
  have hAll (z : (Fin (n+1) × U) × (Fin (n+1) × U)) (hz : z ∈ range f) :
      z.2.1 ≤ z.1.1 ∧ H z.1.2 z.2.2 ∧
      z ∈ adjacentBackwardCarrier n (Prod.fst : Fin (n+1) × U → _) Prod.fst := by
    obtain ⟨u,rfl⟩ := hz
    exact ⟨Fin.castSucc_lt_succ.le,hr u,mem_iUnion.2 ⟨i,rfl,rfl⟩⟩
  have hme : MeasurableEmbedding f := hf.measurableEmbedding
    (fun u v h => congrArg (fun z => z.1.2) h)
  exact (ae_map_mem_range hme.measurableSet_range hf.aemeasurable).mono hAll


def equalRankRelation (n : ℕ) (H : U → U → Prop) :
    Set ((Fin (n+1) × U) × (Fin (n+1) × U)) :=
  {z | z.2.1 ≤ z.1.1 ∧ H z.1.2 z.2.2}

private theorem measurable_rankDiag (n : ℕ) :
    Measurable (fun x : Fin (n+1) × U => (x,x)) :=
  measurable_id.prodMk measurable_id

theorem equalRankIdentityGraph [StandardBorelSpace U] (n : ℕ) (η : Measure U)
    [IsProbabilityMeasure η] (H : U → U → Prop) (hr : ∀ u, H u u) :
    let a := equalRankPrior n η
    let Q := a.map (fun x => (x,x))
    Q.fst = a ∧ Q.snd = a ∧ Q univ = 1 ∧ (∀ᵐ z ∂Q, z ∈ equalRankRelation n H) := by
  intro a Q
  let _ : IsProbabilityMeasure a := equalRankPrior_probability n η
  have hf := measurable_rankDiag (U:=U) n
  have hm : Q.fst = a := by
    change (a.map (fun x => (x,x))).map Prod.fst = a
    rw [Measure.map_map measurable_fst hf]
    exact Measure.map_id
  have hn : Q.snd = a := by
    change (a.map (fun x => (x,x))).map Prod.snd = a
    rw [Measure.map_map measurable_snd hf]
    exact Measure.map_id
  have hc : Q univ = 1 := by
    change a.map (fun x => (x,x)) univ = 1
    rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ]
  have he := hf.measurableEmbedding (fun _ _ h => congrArg Prod.fst h)
  refine ⟨hm,hn,hc,?_⟩
  apply (ae_map_mem_range he.measurableSet_range hf.aemeasurable).mono
  rintro _ ⟨x,rfl⟩
  exact ⟨le_rfl,hr x.2⟩

theorem frontierOldGraphLaw_finite (n : ℕ) (η : Measure U) [IsProbabilityMeasure η] :
    IsFiniteMeasure (frontierOldGraphLaw n η) := by
  let _ := equalRankPrior_probability n η
  have h := (frontierOldGraphLaw_marginals n η).1 univ
  rw [Measure.fst_univ] at h
  exact ⟨h.trans_lt (measure_lt_top _ _)⟩

theorem equal_prior_sharp_no_gain [StandardBorelSpace U] (n : ℕ) (η : Measure U)
    [IsProbabilityMeasure η] (H : U → U → Prop) (L : ℝ) (hr : ∀ u, H u u)
    (hL : L < 2*(n : ℝ)+1)
    (Q : Measure ((Fin (n+1) × U) × (Fin (n+1) × U))) [IsFiniteMeasure Q]
    (hQX : Q.fst ≤ equalRankPrior n η) (hQY : Q.snd ≤ equalRankPrior n η)
    (hQ : ∀ᵐ z ∂Q, z ∈ equalRankRelation n H) :
    let P := frontierOldGraphLaw n η
    letI : IsFiniteMeasure P := frontierOldGraphLaw_finite n η
    (Q.toSignedMeasure-P.toSignedMeasure).totalVariation.real univ ≤
      L*(Q.real univ-P.real univ) → Q.real univ ≤ (n : ℝ) / ((n : ℝ)+1) := by
  intro P
  let a := equalRankPrior n η
  let _ : IsProbabilityMeasure a := equalRankPrior_probability n η
  let _ : IsFiniteMeasure P := ⟨by
    have h := (frontierOldGraphLaw_marginals n η).1 univ
    rw [Measure.fst_univ] at h
    exact h.trans_lt (measure_lt_top a _)⟩
  intro hUp
  have hLower := triangular_frontier_variation measurable_fst measurable_fst a a P Q hQX hQY
    (hQ.mono (fun _ h => h.1)) (fun _ => le_rfl) (frontierOldGraphLaw_mass n η)
    ((frontierOldGraphLaw_carried n η H hr).mono (fun _ h => h.2.2))
  have hm := frontierOldGraphLaw_mass n η
  change P.real univ = _ at hm
  by_contra! hBad
  have hP : L*(Q.real univ-P.real univ) <
      (2*(n : ℝ)+1)*(Q.real univ-P.real univ) :=
    mul_lt_mul_of_pos_right hL (sub_pos.2 (hm.symm ▸ hBad))
  exact (not_lt_of_ge (hLower.trans hUp)) hP


theorem equalRankPrior_nullSingleton [MeasurableSingletonClass U] (n : ℕ) (η : Measure U) [NullSingletonClass η] :
    NullSingletonClass (equalRankPrior n η) where
  measure_singleton x := by
    rw [equalRankPrior,Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ (measurableSet_singleton x)]
    have h (i : Fin (n+1)) : η.map (rankLayer n i) {x} = 0 := by
      rw [Measure.map_apply (measurable_rankLayer n i) (measurableSet_singleton x)]
      apply measure_mono_null (t:={x.2}) (fun u hu => ?_) (measure_singleton _)
      change rankLayer n i u = x at hu
      exact congrArg Prod.snd hu
    simp_rw [h,tsum_zero,mul_zero]

def rankOrbitStep (n : ℕ) (p : Equiv.Perm (Fin (n+1))) (g : U → U)
    (x : Fin (n+1) × U) : Fin (n+1) × U := (p x.1,g x.2)

theorem rankOrbitStep_measurable (n : ℕ) (p : Equiv.Perm (Fin (n+1))) (g : U → U)
    (hg : Measurable g) : Measurable (rankOrbitStep n p g) :=
  ((measurable_of_countable p).comp measurable_fst).prodMk (hg.comp measurable_snd)

theorem rankOrbitStep_preserves (n : ℕ) (η : Measure U) (p : Equiv.Perm (Fin (n+1))) (g : U → U)
    (hg : MeasurePreserving g η η) :
    MeasurePreserving (rankOrbitStep n p g) (equalRankPrior n η) (equalRankPrior n η) := by
  have hm := rankOrbitStep_measurable n p g hg.measurable
  refine ⟨hm,?_⟩
  rw [equalRankPrior,Measure.map_smul _ hm.aemeasurable,Measure.map_sum hm.aemeasurable]
  congr 1
  apply Measure.ext
  intro A hA
  rw [Measure.sum_apply _ hA,Measure.sum_apply _ hA]
  have hEq (i : Fin (n+1)) : (η.map (rankLayer n i)).map (rankOrbitStep n p g) =
      η.map (rankLayer n (p i)) := by
    rw [Measure.map_map hm (measurable_rankLayer n i)]
    have he : rankOrbitStep n p g ∘ rankLayer n i = rankLayer n (p i) ∘ g := rfl
    rw [he,← Measure.map_map (measurable_rankLayer n (p i)) hg.measurable,hg.map_eq]
  simp only [hEq]
  exact p.tsum_eq (fun i => η.map (rankLayer n i) A)

theorem rankOrbitStep_joint {G : Type*} [MeasurableSpace G] (n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin (n+1)))] [MeasurableSingletonClass (Equiv.Perm (Fin (n+1)))]
    (act : G × U → U) (ha : Measurable act) :
    Measurable (fun z : (Equiv.Perm (Fin (n+1)) × G) × (Fin (n+1) × U) =>
      rankOrbitStep n z.1.1 (fun u => act (z.1.2,u)) z.2) := by
  have hm : Measurable (fun p : Equiv.Perm (Fin (n+1)) × Fin (n+1) => p.1 p.2) :=
    measurable_of_countable _
  exact (hm.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd))).prodMk
      (ha.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

omit [MeasurableSpace U] in
theorem rankOrbitStep_orbit {G : Type*} (n : ℕ) (act : G → U → U) (x y : Fin (n+1) × U) :
    (∃ p : Equiv.Perm (Fin (n+1)), ∃ g : G, rankOrbitStep n p (act g) x = y) ↔
      ∃ g : G, act g x.2 = y.2 := by
  classical
  constructor
  · rintro ⟨p,g,h⟩
    exact ⟨g,congrArg Prod.snd h⟩
  · rintro ⟨g,hg⟩
    refine ⟨Equiv.swap x.1 y.1,g,Prod.ext ?_ hg⟩
    exact Equiv.swap_apply_left _ _

end EqualPriorExample



#print axioms equalRankPrior_nullSingleton
#print axioms rankOrbitStep_preserves
#print axioms rankOrbitStep_joint
#print axioms rankOrbitStep_orbit

theorem sharp_frontier_length_bounds (L : ℝ) (hL : 1 ≤ L) :
    let k := ⌊(L-1)/2⌋₊
    2*(k : ℝ)+1 ≤ L ∧ L < 2*((k+1 : ℕ) : ℝ)+1 := by
  intro k
  have hLower : (k : ℝ) ≤ (L-1)/2 := Nat.floor_le (by linarith)
  have hUpper : (L-1)/2 < (k : ℝ)+1 := Nat.lt_floor_add_one _
  constructor
  · linarith
  · push_cast
    linarith

/-- The zero fraction is sharp below unit price, including for
deterministic graph plans with an available full identity map. -/
theorem sub_unit_price_cannot_increase (P Q : Measure Z)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (L : ℝ) (hL : L < 1)
    (hCost : (Q.toSignedMeasure-P.toSignedMeasure).totalVariation.real univ ≤
      L*(Q.real univ-P.real univ)) :
    Q.real univ ≤ P.real univ := by
  by_contra! hM
  have h := mul_lt_mul_of_pos_right hL (sub_pos.2 hM)
  rw [one_mul] at h
  exact (not_lt_of_ge ((mass_variation_lower P Q).trans hCost)) h

/-- The worst-case fraction at each finite price is realized by one
explicit partial Borel map for any probability base. The competitor at
mass one is also an actual Borel map (the identity). Every subplan
respecting the same legal relation and equal priors is subject to the
same upper obstruction, even if it need not extend the start's domain. -/
theorem exact_frontier_sharp_equal_prior
    {U : Type*} [MeasurableSpace U] [StandardBorelSpace U]
    (η : Measure U) [IsProbabilityMeasure η]
    (H : U → U → Prop) (hr : ∀ u, H u u) (L : ℝ) (hL : 1 ≤ L) :
    let k := ⌊(L-1)/2⌋₊
    let n := k+1
    let a := equalRankPrior n η
    let S := equalRankRelation n H
    let D := frontierOldDomain (U:=U) n
    let T := frontierOldMap (U:=U) n
    let P := frontierOldGraphLaw n η
    letI : IsFiniteMeasure P := frontierOldGraphLaw_finite n η
    let I := a.map (fun x => (x,x))
    P = (a.restrict D).map (fun x => (x,T x)) ∧
    MeasurableSet D ∧ Measurable T ∧ P.fst ≤ a ∧ P.snd ≤ a ∧
     (∀ x ∈ D, (x,T x) ∈ S) ∧
     P.real univ = ((k : ℝ)+1)/((k : ℝ)+2) ∧
     I.fst = a ∧ I.snd = a ∧ I univ = 1 ∧ (∀ᵐ z ∂I, z ∈ S) ∧
     ∀ (Q : Measure ((Fin (n+1) × U) × (Fin (n+1) × U))) [IsFiniteMeasure Q],
       Q.fst ≤ a → Q.snd ≤ a → (∀ᵐ z ∂Q, z ∈ S) →
       (Q.toSignedMeasure-P.toSignedMeasure).totalVariation.real univ ≤
          L*(Q.real univ-P.real univ) →
       Q.real univ ≤ ((k : ℝ)+1)/((k : ℝ)+2) := by
  intro k n a S D T P I
  let _ := frontierOldGraphLaw_finite n η
  obtain ⟨hPX,hPY⟩ := frontierOldGraphLaw_marginals n η
  obtain ⟨hIX,hIY,hIU,hIR⟩ := equalRankIdentityGraph n η H hr
  have hT (x : Fin (n+1) × U) (hx : x ∈ D) : (x,T x) ∈ S := by
    have ht (j : Fin (n+1)) : j ≠ 0 → backwardLabel n j ≤ j :=
      Fin.cases (fun hh => False.elim (hh rfl))
        (fun i _ => by simpa only [backwardLabel_succ] using (show i.castSucc ≤ i.succ from Fin.castSucc_lt_succ.le))
        j
    exact ⟨ht x.1 hx,hr _⟩
  have hTmass := frontierOldGraphLaw_mass n η
  change P.real univ = _ at hTmass
  have hN : (n : ℝ) = (k : ℝ)+1 := by simp [n]
  have hVal : (n : ℝ)/((n : ℝ)+1) = ((k : ℝ)+1)/((k : ℝ)+2) := by
    rw [hN]
    congr 1
    ring
  refine ⟨rfl,measurable_frontierOldDomain n,measurable_frontierOldMap n,hPX,hPY,hT,
    hTmass.trans hVal,hIX,hIY,hIU,hIR,?_⟩
  intro Q hQFin hQX hQY hQ hCost
  have hUpper : L < 2*(n : ℝ)+1 := (sharp_frontier_length_bounds L hL).2
  exact (equal_prior_sharp_no_gain n η H L hr hUpper Q hQX hQY hQ hCost).trans_eq hVal



section CircleInstances

abbrev FrontierCircle := AddCircle (1 : ℝ)
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
local instance : MeasurableSpace FrontierCircle := borel _
local instance : BorelSpace FrontierCircle := ⟨rfl⟩

private def frontierCircleCompact : TopologicalSpace.PositiveCompacts FrontierCircle :=
  ⟨⟨univ,isCompact_univ⟩,by simp⟩

noncomputable def frontierCircleLaw : Measure FrontierCircle :=
  Measure.addHaarMeasure frontierCircleCompact

instance frontierCircle_probability : IsProbabilityMeasure frontierCircleLaw :=
  ⟨Measure.addHaarMeasure_self (K₀:=frontierCircleCompact)⟩

private theorem frontierCircle_infinite : Infinite FrontierCircle := by
  have ht : (Ico (0 : ℝ) (0+(1:ℝ))).Infinite := Set.Ico_infinite (by norm_num)
  let _ := ht.to_subtype
  exact Infinite.of_injective (AddCircle.equivIco (1:ℝ) 0).symm
    (AddCircle.equivIco (1:ℝ) 0).symm.injective

instance frontierCircle_nullSingleton : NullSingletonClass frontierCircleLaw where
  measure_singleton x := by
    let _ := frontierCircle_infinite
    let _ : frontierCircleLaw.IsAddHaarMeasure := by unfold frontierCircleLaw; infer_instance
    rw [Measure.addHaar_singleton frontierCircleLaw x]
    by_contra h
    have he : frontierCircleLaw univ = ⊤ := (Set.infinite_univ : (univ : Set FrontierCircle).Infinite).meas_eq_top
      ⟨frontierCircleLaw {0},h,fun u _ => (Measure.addHaar_singleton frontierCircleLaw u).ge⟩
    exact (measure_ne_top _ _) he

theorem frontierCircle_uncountable : ¬ Countable FrontierCircle := by
  intro h
  let _ := h
  have he : frontierCircleLaw (⋃ x : FrontierCircle, {x}) = 0 :=
    measure_iUnion_null_iff.2 (fun x => measure_singleton x)
  rw [show (⋃ x : FrontierCircle, {x}) = univ by ext u; simp,measure_univ] at he
  exact one_ne_zero he

def frontierCircleStep (n : ℕ) (diffuse : Bool)
    (p : Equiv.Perm (Fin (n+1))) (g : FrontierCircle) (x : Fin (n+1) × FrontierCircle) :
    Fin (n+1) × FrontierCircle :=
  rankOrbitStep n p (if diffuse then (fun u => g+u) else id) x

theorem frontierCircleStep_unit (n : ℕ) (diffuse : Bool) (x : Fin (n+1) × FrontierCircle) :
    frontierCircleStep n diffuse 1 0 x = x := by
  cases diffuse <;> simp [frontierCircleStep,rankOrbitStep]

theorem frontierCircleStep_comp (n : ℕ) (diffuse : Bool)
    (p q : Equiv.Perm (Fin (n+1))) (g h : FrontierCircle) (x : Fin (n+1) × FrontierCircle) :
    frontierCircleStep n diffuse p g (frontierCircleStep n diffuse q h x) =
      frontierCircleStep n diffuse (p*q) (g+h) x := by
  cases diffuse <;> simp [frontierCircleStep,rankOrbitStep,add_assoc]

theorem frontierCircleStep_preserves (n : ℕ) (diffuse : Bool)
    (p : Equiv.Perm (Fin (n+1))) (g : FrontierCircle) :
    MeasurePreserving (frontierCircleStep n diffuse p g)
      (equalRankPrior n frontierCircleLaw) (equalRankPrior n frontierCircleLaw) := by
  let _ : frontierCircleLaw.IsAddHaarMeasure := by unfold frontierCircleLaw; infer_instance
  apply rankOrbitStep_preserves
  cases diffuse
  · exact MeasurePreserving.id _
  · exact measurePreserving_add_left _ g

theorem frontierCircleStep_joint (n : ℕ) (diffuse : Bool)
    [MeasurableSpace (Equiv.Perm (Fin (n+1)))] [MeasurableSingletonClass (Equiv.Perm (Fin (n+1)))] :
    Measurable (fun z : (Equiv.Perm (Fin (n+1)) × FrontierCircle) × (Fin (n+1) × FrontierCircle) =>
      frontierCircleStep n diffuse z.1.1 z.1.2 z.2) := by
  cases diffuse
  · exact rankOrbitStep_joint n Prod.snd measurable_snd
  · exact rankOrbitStep_joint n (fun v : FrontierCircle × FrontierCircle => v.1+v.2) measurable_add

theorem frontierCircleStep_orbits (n : ℕ) (diffuse : Bool)
    (x y : Fin (n+1) × FrontierCircle) :
    (∃ p : Equiv.Perm (Fin (n+1)), ∃ g : FrontierCircle, frontierCircleStep n diffuse p g x = y) ↔
      diffuse = true ∨ x.2 = y.2 := by
  refine (rankOrbitStep_orbit n (fun g : FrontierCircle => if diffuse then (fun u => g+u) else id) x y).trans ?_
  cases diffuse
  · exact ⟨fun ⟨_,h⟩ => Or.inr h,fun h => ⟨0,h.resolve_left (by decide)⟩⟩
  · exact ⟨fun _ => Or.inl rfl,fun _ => ⟨y.2-x.2,sub_add_cancel _ _⟩⟩

theorem frontierCircleStep_finite_orbit (n : ℕ) (x : Fin (n+1) × FrontierCircle) :
    {y | ∃ p : Equiv.Perm (Fin (n+1)), ∃ g : FrontierCircle, frontierCircleStep n false p g x = y}.Finite := by
  have h := (finite_univ : (univ : Set (Fin (n+1))).Finite).image (fun i => (i,x.2))
  apply h.subset
  intro y hy
  have hy' := (frontierCircleStep_orbits n false x y).1 hy
  exact ⟨y.1,mem_univ _,Prod.ext rfl (hy'.resolve_left (by decide))⟩

theorem frontierCircleStep_uncountable_orbit (n : ℕ) (x : Fin (n+1) × FrontierCircle) :
    ¬ {y | ∃ p : Equiv.Perm (Fin (n+1)), ∃ g : FrontierCircle, frontierCircleStep n true p g x = y}.Countable := by
  intro h
  apply frontierCircle_uncountable
  apply Set.countable_univ_iff.mp
  apply (h.image Prod.snd).mono
  intro u _
  exact ⟨(0,u),(frontierCircleStep_orbits n true x (0,u)).2 (Or.inl rfl),rfl⟩


local instance frontierPermTop (n : ℕ) : TopologicalSpace (Equiv.Perm (Fin n)) := ⊥
local instance frontierPermDiscrete (n : ℕ) : DiscreteTopology (Equiv.Perm (Fin n)) := ⟨rfl⟩
local instance frontierPermMeas (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := borel _
local instance frontierPermBorel (n : ℕ) : BorelSpace (Equiv.Perm (Fin n)) := ⟨rfl⟩

abbrev FrontierActionGroup (n : ℕ) :=
  Equiv.Perm (Fin (n+1)) × Multiplicative FrontierCircle

abbrev frontierCircleAction (n : ℕ) (diffuse : Bool) :
    MulAction (FrontierActionGroup n) (Fin (n+1) × FrontierCircle) where
  smul p x := frontierCircleStep n diffuse p.1 p.2.toAdd x
  one_smul := frontierCircleStep_unit n diffuse
  mul_smul p q x := (frontierCircleStep_comp n diffuse p.1 q.1 p.2.toAdd q.2.toAdd x).symm

theorem frontierCircleActionGroup_polish (n : ℕ) : PolishSpace (FrontierActionGroup n) :=
  inferInstance

theorem frontierCircleActionGroup_topological (n : ℕ) :
    IsTopologicalGroup (FrontierActionGroup n) := inferInstance

theorem frontierCircleAction_continuous (n : ℕ) (diffuse : Bool) :
    Continuous (fun z : FrontierActionGroup n × (Fin (n+1) × FrontierCircle) =>
      (frontierCircleAction n diffuse).smul z.1 z.2) := by
  have hp : Continuous (fun z : Equiv.Perm (Fin (n+1)) × Fin (n+1) => z.1 z.2) :=
    continuous_of_discreteTopology
  have hFirst := hp.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_fst.comp continuous_snd) :
      Continuous (fun z : FrontierActionGroup n × (Fin (n+1) × FrontierCircle) => (z.1.1,z.2.1)))
  have hSecond : Continuous (fun z : FrontierActionGroup n × (Fin (n+1) × FrontierCircle) => z.2.2) :=
    continuous_snd.comp continuous_snd
  have hAdd : Continuous (fun z : FrontierActionGroup n × (Fin (n+1) × FrontierCircle) => z.1.2.toAdd) :=
    continuous_snd.comp continuous_fst
  cases diffuse
  · exact hFirst.prodMk hSecond
  · exact hFirst.prodMk (hAdd.add hSecond)

theorem frontierCircleAction_preserves (n : ℕ) (diffuse : Bool) (p : FrontierActionGroup n) :
    MeasurePreserving ((frontierCircleAction n diffuse).smul p)
      (equalRankPrior n frontierCircleLaw) (equalRankPrior n frontierCircleLaw) :=
  frontierCircleStep_preserves n diffuse p.1 p.2.toAdd

theorem frontierCirclePrior_diffuse (n : ℕ) :
    NullSingletonClass (equalRankPrior n frontierCircleLaw) :=
  equalRankPrior_nullSingleton n frontierCircleLaw

def frontierCircleLegal (n : ℕ) (diffuse : Bool) :
    Set ((Fin (n+1) × FrontierCircle) × (Fin (n+1) × FrontierCircle)) :=
  {z | z.2.1 ≤ z.1.1 ∧ ∃ g : FrontierActionGroup n,
    (frontierCircleAction n diffuse).smul g z.1 = z.2}

theorem frontierCircleLegal_eq (n : ℕ) (diffuse : Bool) :
    frontierCircleLegal n diffuse = equalRankRelation n (fun x y => diffuse = true ∨ x = y) := by
  ext z
  change (z.2.1 ≤ z.1.1 ∧ ∃ g : FrontierActionGroup n,
    frontierCircleStep n diffuse g.1 g.2.toAdd z.1 = z.2) ↔ (_ ∧ _)
  refine and_congr_right (fun _ => ?_)
  apply Iff.trans _ (frontierCircleStep_orbits n diffuse z.1 z.2)
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g.1,g.2.toAdd,hg⟩
  · rintro ⟨p,g,hg⟩
    exact ⟨(p,Multiplicative.ofAdd g),hg⟩

theorem frontierCircleLegal_borel (n : ℕ) (diffuse : Bool) :
    MeasurableSet (frontierCircleLegal n diffuse) := by
  rw [frontierCircleLegal_eq]
  let v := (Fin (n+1) × FrontierCircle) × (Fin (n+1) × FrontierCircle)
  have hR : MeasurableSet {z : v | z.2.1 ≤ z.1.1} :=
    measurableSet_le (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst)
  change MeasurableSet ({z : v | z.2.1 ≤ z.1.1} ∩ {z : v | diffuse = true ∨ z.1.2 = z.2.2})
  apply hR.inter
  cases diffuse
  · simpa using measurableSet_eq_fun (measurable_snd.comp measurable_fst)
      (measurable_snd.comp measurable_snd)
  · simp

/-- The explicit circle-action sharpness example for each price, with
entirely finite orbits when the flag is false and entirely uncountable
orbits when true. Only the ordered pair of finite rank colors is tested
besides actual orbit membership. -/
theorem tr_frontier_sharp_explicit_circles (diffuse : Bool) (L : ℝ) (hL : 1 ≤ L) :
    let k := ⌊(L-1)/2⌋₊
    let n := k+1
    let a := equalRankPrior n frontierCircleLaw
    let S := frontierCircleLegal n diffuse
    let D := frontierOldDomain (U:=FrontierCircle) n
    let T := frontierOldMap (U:=FrontierCircle) n
    let P := frontierOldGraphLaw n frontierCircleLaw
    letI : IsFiniteMeasure P := frontierOldGraphLaw_finite n frontierCircleLaw
    let I := a.map (fun x => (x,x))
    P = (a.restrict D).map (fun x => (x,T x)) ∧
    MeasurableSet D ∧ Measurable T ∧ P.fst ≤ a ∧ P.snd ≤ a ∧
     (∀ x ∈ D, (x,T x) ∈ S) ∧
     P.real univ = ((k : ℝ)+1)/((k : ℝ)+2) ∧
     I.fst = a ∧ I.snd = a ∧ I univ = 1 ∧ (∀ᵐ z ∂I, z ∈ S) ∧
     ∀ (Q : Measure ((Fin (n+1) × FrontierCircle) × (Fin (n+1) × FrontierCircle)))
        [IsFiniteMeasure Q],
       Q.fst ≤ a → Q.snd ≤ a → (∀ᵐ z ∂Q, z ∈ S) →
       (Q.toSignedMeasure-P.toSignedMeasure).totalVariation.real univ ≤
          L*(Q.real univ-P.real univ) →
        Q.real univ ≤ ((k : ℝ)+1)/((k : ℝ)+2) := by
  dsimp only
  rw [frontierCircleLegal_eq]
  exact exact_frontier_sharp_equal_prior frontierCircleLaw (fun x y => diffuse = true ∨ x=y)
    (fun _ => Or.inr rfl) L hL

end CircleInstances

#print axioms frontierCircleActionGroup_polish
#print axioms frontierCircleAction_continuous
#print axioms frontierCircleLegal_borel
#print axioms tr_frontier_sharp_explicit_circles

#print axioms frontierCircle_nullSingleton
#print axioms frontierCircleStep_unit
#print axioms frontierCircleStep_comp
#print axioms frontierCircleStep_preserves
#print axioms frontierCircleStep_joint
#print axioms frontierCircleStep_finite_orbit
#print axioms frontierCircleStep_uncountable_orbit
#print axioms exact_frontier_sharp_equal_prior
#print axioms equalRankIdentityGraph
#print axioms equal_prior_sharp_no_gain
#print axioms sharp_frontier_length_bounds
#print axioms sub_unit_price_cannot_increase

#print axioms frontierOldGraphLaw_marginals
#print axioms frontierOldGraphLaw_mass
#print axioms frontierOldGraphLaw_carried
#print axioms mass_and_old_carrier_variation_lower
#print axioms triangular_adjacent_backward_loss
#print axioms triangular_frontier_variation
end InvariantsUniversality.Transport.SharpRepair
