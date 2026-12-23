module

public import RecoverableLabels
public import MeasureSigmaJoin
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Order.LiminfLimsup

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators symmDiff
namespace InvariantsAndUniversality.MeasureGeometry

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option maxHeartbeats 900000

noncomputable def observationCapacity (P : Y → Measure S) (C : Set S) : ℝ≥0∞ := ⨆ y, P y C

theorem observationCapacity_mono {P : Y → Measure S} {C D : Set S} (h : C ⊆ D) :
    observationCapacity P C ≤ observationCapacity P D :=
  iSup_mono (fun _ => measure_mono h)

theorem observationCapacity_eq_available
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {C : Set S} (hC : MeasurableSet C) {A : Set X} (hA : ConditionalAvailability P p μ C A) :
    observationCapacity P C = μ A ∧ ∃ y, P y C = μ A := by
  obtain ⟨y,hy⟩ := hA.attains P hp μ hP hFull hC
  have he (z : Y) : (((P z).restrict C).map p) univ = P z C := by
    rw [Measure.map_apply hp MeasurableSet.univ,preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have hym : P y C = μ A := by
    rw [← he y,hy,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  refine ⟨le_antisymm (iSup_le fun z => ?_) (hym ▸ le_iSup (fun z => P z C) y),y,hym⟩
  have hh := hA.upper z univ
  rwa [he z,Measure.restrict_apply MeasurableSet.univ,univ_inter] at hh

private theorem rankOne_conull_for_observations (P : Y → Measure S) [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X)
    (hP : ∀ y, (P y).map p = μ) {R : Set X}
    (hR : ObservationRankLevel P p μ {C | MeasurableSet C} 1 R) :
    μ Rᶜ = 0 := by
  by_contra hn
  let y : Y := Classical.choice ‹Nonempty Y›
  let ρ := (P y).restrict (p ⁻¹' Rᶜ)
  have hρ : ρ.map p = μ.restrict Rᶜ := by
    rw [show ρ = (P y).restrict (p ⁻¹' Rᶜ) from rfl,← Measure.restrict_map hp hR.1.compl,hP]
  have hObs : RankObservedOn P p μ {C | MeasurableSet C} Rᶜ 1 := by
    refine ⟨Rᶜ,Subset.rfl,hR.1.compl,bot_lt_iff_ne_bot.mpr hn,fun _ => univ,
      fun _ => MeasurableSet.univ,?_,fun _ => ⟨ρ,⟨?_,hρ⟩,?_⟩⟩
    · intro i j hne
      exact (hne (Subsingleton.elim i j)).elim
    · exact (CountablyGeneratedAC.generator P y).mono Measure.restrict_le_self
    · simp
  have hh := (hR.2 Rᶜ hR.1.compl).mpr hObs
  rw [compl_inter_self,measure_empty] at hh
  exact (lt_irrefl _ hh)

structure RankHeadControl (P : Y → Measure S) (p : S → X) (μ : Measure X)
    (R : ℕ → Set X) (N : ℕ) where
  controller : Measure S
  finite : IsFiniteMeasure controller
  in_band : CountablyGeneratedAC P controller
  dominates : ∀ y, (P y).restrict (p ⁻¹' (R (N+1))ᶜ) ≤ controller

theorem finiteSimplex_headControl
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ)
    {R : ℕ → Set X} (hAnti : Antitone R)
    (hR : ∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (z : PositiveSimplexNormalForm P p μ (⋃ n, R n \ R (n+1))
      (fun j => (⋃ n, R n \ R (n+1)) ∩ R (j+1))) (N : ℕ) :
    Nonempty (RankHeadControl P p μ R N) := by
  classical
  let L := ⋃ n, R n \ R (n+1)
  let G := (R (N+1))ᶜ
  let U := ⋂ n, R n
  let τ := Measure.sum (fun j : Fin N => z.row j.val)
  have hG : MeasurableSet G := (hR (N+1)).1.compl
  have hL : MeasurableSet L := MeasurableSet.iUnion (fun n => (hR n).1.diff (hR (n+1)).1)
  have h1 : μ (R 1)ᶜ = 0 := rankOne_conull_for_observations P hp μ hP (hR 1)
  have hG0 : μ (G \ L) = 0 := by
    have hr : (L ∩ R 1) ∪ U = R 1 := rankLevel_finite_or_infinite hAnti 1
    apply measure_mono_null _ h1
    intro x hx hx'
    have hr' : x ∈ (L ∩ R 1) ∪ U := by rwa [hr]
    exact hr'.elim (fun h => hx.2 h.1) (fun h => hx.1 (mem_iInter.mp h (N+1)))
  have hq (j : Fin N) : IsFiniteMeasure (z.row j.val) := z.row_finite hp j.val
  let (j : Fin N) := hq j
  have ht : IsFiniteMeasure τ := by
    rw [show τ = Measure.sum (fun j : Fin N => z.row j.val) from rfl, Measure.sum_fintype]
    infer_instance
  refine ⟨⟨τ,ht,CountablyGeneratedAC.sum (fun j : Fin N => z.generated j.val),fun y => ?_⟩⟩
  have hyL : (P y).restrict (p ⁻¹' G) = ((P y).restrict (p ⁻¹' L)).restrict (p ⁻¹' G) := by
    rw [Measure.restrict_restrict (hp hG)]
    apply Measure.restrict_congr_set
    have hzero : P y (p ⁻¹' (G \ L)) = 0 := by rw [← Measure.map_apply hp (hG.diff hL),hP,hG0]
    have hh : ∀ᵐ x ∂P y, x ∉ p ⁻¹' (G \ L) := by
      apply ae_iff.mpr
      rw [show {x | ¬ ¬ x ∈ p ⁻¹' (G \ L)} = p ⁻¹' (G \ L) by ext; simp]
      exact hzero
    filter_upwards [hh] with x hx
    exact propext ⟨fun h => ⟨h,by by_contra hn; exact hx ⟨h,hn⟩⟩,And.left⟩
  rw [hyL,z.decompose (P y) (CountablyGeneratedAC.generator P y),Measure.restrict_sum _ (hp hG)]
  let a (j : ℕ) := ((P y).restrict (z.carrier j)).restrict (p ⁻¹' G)
  have hz (j : ℕ) (h : N ≤ j) : a j = 0 := by
    apply Measure.restrict_eq_zero.mpr
    apply z.coordinate_ac (CountablyGeneratedAC.generator P y) j
    rw [← Measure.map_apply hp hG,z.marginal,Measure.restrict_apply hG]
    have he : G ∩ (L ∩ R (j+1)) = ∅ := by
      ext x
      exact ⟨fun hx => hx.1 (hAnti (Nat.succ_le_succ h) hx.2.2),False.elim⟩
    rw [he,measure_empty]
  have he : Measure.sum a = Measure.sum (fun j : Fin N => a j.val) := by
    ext E hE
    simp only [Measure.sum_apply _ hE]
    conv_rhs => rw [tsum_fintype,Fin.sum_univ_eq_sum_range (fun k : ℕ => a k E)]
    apply tsum_eq_sum
    intro j hj
    simp [hz j (le_of_not_gt (fun hh => hj (Finset.mem_range.mpr hh)))]
  change Measure.sum a ≤ τ
  rw [he]
  intro E
  simp only [τ,Measure.sum_apply_of_countable]
  exact ENNReal.tsum_le_tsum (fun j => (Measure.restrict_le_self.trans (z.originalDomination y j.val)) E)

theorem RankHeadControl.capacity_bound {P : Y → Measure S}
    {p : S → X} (hp : Measurable p) {μ : Measure X} (hP : ∀ y, (P y).map p = μ)
    {R : ℕ → Set X} {N : ℕ} (hR : MeasurableSet (R (N+1)))
    (z : RankHeadControl P p μ R N) (C : Set S) :
    observationCapacity P C ≤ z.controller C + μ (R (N+1)) := by
  apply iSup_le
  intro y
  let E := p ⁻¹' (R (N+1))
  have hE : MeasurableSet E := hp hR
  have hm : P y E = μ (R (N+1)) := by rw [← Measure.map_apply hp hR,hP]
  calc
    P y C = ((P y).restrict Eᶜ) C + ((P y).restrict E) C := by
      rw [← Measure.add_apply,add_comm,Measure.restrict_add_restrict_compl hE]
    _ ≤ z.controller C + μ (R (N+1)) := by
      refine add_le_add (by simpa only [E,preimage_compl] using z.dominates y C) ?_
      exact (measure_mono (subset_univ C)).trans_eq (by
        rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,hm])

theorem observationCapacity_limsup_le_infinite
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ)
    {R : ℕ → Set X} (hAnti : Antitone R)
    (hR : ∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (z : PositiveSimplexNormalForm P p μ (⋃ n, R n \ R (n+1))
      (fun j => (⋃ n, R n \ R (n+1)) ∩ R (j+1)))
    (C : ℕ → Set S) (hC : ∀ i, MeasurableSet (C i)) (hd : Pairwise (Function.onFun Disjoint C)) :
    limsup (fun j => observationCapacity P (C j)) atTop ≤ μ (⋂ n, R n) := by
  let T (n : ℕ) := R (n+1)
  have ht (n) : MeasurableSet (T n) := (hR (n+1)).1
  have htA : Antitone T := fun i j h => hAnti (Nat.succ_le_succ h)
  have hU : (⋂ n, T n) = ⋂ n, R n := by
    ext x
    constructor
    · intro h
      refine mem_iInter.mpr (fun n => ?_)
      exact hAnti (Nat.le_succ n) (mem_iInter.mp h n)
    · exact fun h => mem_iInter.mpr (fun n => mem_iInter.mp h (n+1))
  have hq (N : ℕ) : limsup (fun j => observationCapacity P (C j)) atTop ≤ μ (T N) := by
    obtain ⟨a⟩ := finiteSimplex_headControl P hp μ hP hAnti hR z N
    let := a.finite
    have hsum : (∑' j, a.controller (C j)) ≠ ∞ := by
      rw [← measure_iUnion hd hC]
      exact measure_ne_top _ _
    have hh := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum
    have hF : Tendsto (fun j => a.controller (C j) + μ (T N)) atTop (𝓝 (0 + μ (T N))) :=
      hh.add tendsto_const_nhds
    have he := (limsup_le_limsup (Eventually.of_forall (fun j =>
      a.capacity_bound hp hP (ht N) (C j)))).trans_eq hF.limsup_eq
    simpa only [zero_add] using he
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (fun n => (ht n).nullMeasurableSet)
    htA ⟨0,measure_ne_top _ _⟩
  rw [hU] at hlim
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hq)

#print axioms observationCapacity_eq_available
#print axioms finiteSimplex_headControl
#print axioms observationCapacity_limsup_le_infinite

section OriginalClopenDefect

open TopologicalSpace

local instance obsStoneBorel (A : ConcreteSetAlgebra S) : MeasurableSpace (RawStoneSpace A) :=
  borel _
local instance obsStoneBorelSpace (A : ConcreteSetAlgebra S) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩

def observationCharge (A : ConcreteSetAlgebra S)
    (hA : ∀ C ∈ A.events, MeasurableSet C) (ν : Measure S) [IsFiniteMeasure ν] :
    FinitePositiveEventCharge A where
  value u := ν u.1
  empty := measure_empty
  finite_univ := measure_ne_top _ _
  add_disjoint _ v hd := measure_union hd (hA _ v.2)

noncomputable def observationRadon (A : ConcreteSetAlgebra S)
    (hA : ∀ C ∈ A.events, MeasurableSet C) (ν : Measure S) [IsFiniteMeasure ν] :
    CompactRadonFiniteMeasure (RawStoneSpace A) :=
  rawChargeRadon (observationCharge A hA ν)

@[simp] theorem observationRadon_hat (A : ConcreteSetAlgebra S)
    (hA : ∀ C ∈ A.events, MeasurableSet C) (ν : Measure S) [IsFiniteMeasure ν] (u : A.Event) :
    ((observationRadon A hA ν).1 : Measure (RawStoneSpace A)) (rawStoneHat A u) = ν u.1 :=
  rawChargeRadon_hat (observationCharge A hA ν) u

@[simp] theorem observationRadon_mass (A : ConcreteSetAlgebra S)
    (hA : ∀ C ∈ A.events, MeasurableSet C) (ν : Measure S) [IsFiniteMeasure ν] :
    ((observationRadon A hA ν).1 : Measure (RawStoneSpace A)) univ = ν univ :=
  rawChargeRadon_mass (observationCharge A hA ν)

private structure StoneEscapeStage {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    (ξ : Measure K) (w : ℕ → ℝ≥0∞) (n : ℕ) where
  previous : Clopens K
  small : ξ (previous : Set K) ≤ ∑ i ∈ Finset.range n, w i

private structure StoneEscapeChoice {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    (ξ : Measure K) (w : ℕ → ℝ≥0∞) (n : ℕ) (u : StoneEscapeStage ξ w n)
    (ν : ℕ → Measure K) (r : ℝ≥0∞) where
  cell : Clopens K
  disjoint : Disjoint (cell : Set K) (u.previous : Set K)
  small : ξ (cell : Set K) ≤ w n
  witness : ℕ
  big : r < ν witness (cell : Set K)

omit [MeasurableSpace S] in
/-- The Stone gliding-hump step. Topology is used only for clopen
evaluations at a narrow tail cluster and regular clopen enlargement. -/
theorem disjointClopens_of_escapingCompacts (A : ConcreteSetAlgebra S)
    (ν : ℕ → CompactRadonFiniteMeasure (RawStoneSpace A)) {m : ℝ≥0∞} (hm : m ≠ ∞)
    (hν : ∀ n, (ν n).1.val univ ≤ m)
    (K : ℕ → Set (RawStoneSpace A)) (hK : ∀ n, IsCompact (K n))
    (hd : Pairwise (Function.onFun Disjoint K))
    {r δ a : ℝ≥0∞} (hδ : 0 < δ) (hδf : δ ≠ ∞)
    (hgap : r+δ+δ ≤ a)
    (hKbig : ∀ j, a < (ν j).1.val (K j) + δ) :
    ∃ C : ℕ → A.Event, Pairwise (fun i j => Disjoint (C i).1 (C j).1) ∧
      ∀ n, ∃ j, r < (ν j).1.val (rawStoneHat A (C n)) := by
  classical
  let Z := RawStoneSpace A
  let μn (n : ℕ) : Measure Z := (ν n).1.val
  let (n : ℕ) : IsFiniteMeasure (μn n) := (ν n).1.2
  obtain ⟨ξ,hξ,hξcl⟩ := (compactRadon_budget_isCompact (S := Z) m hm).exists_mapClusterPt_of_frequently (l := (atTop : Filter ℕ))
    (Eventually.of_forall hν).frequently
  let η : Measure Z := ξ.1.val
  let : η.Regular := ξ.2
  have hsum : (∑' j, η (K j)) ≠ ∞ := by
    rw [← measure_iUnion hd (fun j => (hK j).isClosed.measurableSet)]
    exact measure_ne_top _ _
  have htail := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum
  obtain ⟨v,hv,hvs⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable hδ.ne'
    (fun _ : ℕ => (1 : ℝ≥0∞)) (by simp)
  let w (n : ℕ) := (v n : ℝ≥0∞)
  have hs : (∑' n, w n) < δ := by simpa only [w,one_mul] using hvs
  have hw (n) : 0 < w n := ENNReal.coe_pos.mpr (hv n)
  let D (n : ℕ) := StoneEscapeStage η w n
  have chooseNext (n : ℕ) (u : D n) : Nonempty (StoneEscapeChoice η w n u μn r) := by
    have hUcl : IsClopen (u.previous : Set Z) := u.previous.isClopen
    have hU : η (u.previous : Set Z) < δ := u.small.trans_lt
      ((ENNReal.sum_le_tsum (Finset.range n)).trans_lt hs)
    obtain ⟨B,hB⟩ := rawStoneHat_surj_clopen A hUcl
    have hcont : Continuous (fun θ : CompactRadonFiniteMeasure Z =>
        θ.1.val.real (u.previous : Set Z)) := by
      rw [← hB]
      exact rawStone_continuous_hatValue B
    have hto : η.real (u.previous : Set Z) < δ.toReal :=
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) hδf).mpr hU
    have hfreq : ∃ᶠ j in atTop, (μn j) (u.previous : Set Z) < δ := by
      have h := hξcl.frequently (hcont.continuousAt (Iio_mem_nhds hto))
      apply h.mono
      intro j hj
      exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) hδf).mp hj
    obtain ⟨j,hj,hjU⟩ := ((tendsto_order.mp htail).2 (w n) (hw n) |>.and_frequently hfreq).exists
    let K' := K j \ (u.previous : Set Z)
    have hK' : IsCompact K' := (hK j).diff hUcl.isOpen
    have hηK' : η K' < w n := (measure_mono sdiff_subset).trans_lt hj
    obtain ⟨O,hKO,hO,hηO⟩ := Set.exists_isOpen_lt_of_lt (μ := η) K' (w n) hηK'
    obtain ⟨C,hKC,hCO⟩ := compact_has_clopen_neighborhood hK'
      (hO.inter hUcl.isClosed.isOpen_compl)
      (fun x hx => ⟨hKO hx,hx.2⟩) (rawStoneHat_basis_all_clopens A)
    refine ⟨⟨C,disjoint_left.mpr (fun _ hx hy => (hCO hx).2 hy),?_,j,?_⟩⟩
    · exact (measure_mono (hCO.trans inter_subset_left)).trans hηO.le
    · by_contra! hR
      have hsub : K j ⊆ (C : Set Z) ∪ (u.previous : Set Z) := by
        intro x hx
        by_cases h : x ∈ (u.previous : Set Z)
        · exact Or.inr h
        · exact Or.inl (hKC ⟨hx,h⟩)
      have hbound : μn j (K j) ≤ r+δ := (measure_mono hsub).trans
        ((measure_union_le _ _).trans (add_le_add hR hjU.le))
      exact (not_lt_of_ge ((add_le_add hbound (le_rfl (a := δ))).trans hgap)) (hKbig j)
  let choice (n : ℕ) (u : D n) := Classical.choice (chooseNext n u)
  let next (n : ℕ) (u : D n) : D (n+1) := by
    let c := choice n u
    refine ⟨⟨(u.previous : Set Z) ∪ (c.cell : Set Z),u.previous.isClopen.union c.cell.isClopen⟩,?_⟩
    rw [Finset.sum_range_succ]
    exact (measure_union_le _ _).trans (add_le_add u.small c.small)
  let seq (n : ℕ) : D n := Nat.rec ⟨⟨∅,isClopen_empty⟩,by simp⟩ next n
  let cell (n : ℕ) := (choice n (seq n)).cell
  have hprev : Monotone (fun n => ((seq n).previous : Set Z)) :=
    monotone_nat_of_le_succ (fun _ => subset_union_left)
  have hcell (n : ℕ) : (cell n : Set Z) ⊆ ((seq (n+1)).previous : Set Z) :=
    subset_union_right
  have hcd : Pairwise (fun i j => Disjoint (cell i : Set Z) (cell j : Set Z)) := by
    have hh (i j : ℕ) (hij : i < j) : Disjoint (cell i : Set Z) (cell j : Set Z) :=
      ((choice j (seq j)).disjoint.symm).mono ((hcell i).trans (hprev hij)) Subset.rfl
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hh i j h
    · exact (hh j i h).symm
  choose C hC using fun n => rawStoneHat_surj_clopen A (cell n).isClopen
  refine ⟨C,?_,fun n => ⟨(choice n (seq n)).witness,?_⟩⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    have hi' : rawStonePoint A x ∈ rawStoneHat A (C i) :=
      (rawStoneHat_at_point A (C i) x).mpr hi
    have hj' : rawStonePoint A x ∈ rawStoneHat A (C j) :=
      (rawStoneHat_at_point A (C j) x).mpr hj
    rw [hC i] at hi'
    rw [hC j] at hj'
    exact disjoint_left.mp (hcd hij) hi' hj'
  · rw [hC n]
    exact (choice n (seq n)).big

#print axioms disjointClopens_of_escapingCompacts

def SparseHighCapacity (A : ConcreteSetAlgebra S) (P : Y → Measure S) (c : ℝ≥0∞) : Prop :=
  ∀ (τ : Measure (RawStoneSpace A)) [IsFiniteMeasure τ], ∀ ε > (0 : ℝ≥0∞),
    ∃ u : A.Event, τ (rawStoneHat A u) < ε ∧ ∃ y, c < P y u.1

theorem disjointObservationFamilies_from_sparse
    (A : ConcreteSetAlgebra S) (hA : ∀ C ∈ A.events, MeasurableSet C)
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)]
    {m : ℝ≥0∞} (hm : m ≠ ∞) (hM : ∀ y, P y univ ≤ m)
    {r δ a : ℝ≥0∞} (hδ : 0 < δ) (hδf : δ ≠ ∞)
    (hgap : r+δ+δ ≤ a) (hSparse : SparseHighCapacity A P a) :
    ∃ C : ℕ → A.Event, Pairwise (fun i j => Disjoint (C i).1 (C j).1) ∧
      ∀ n, r < observationCapacity P (C n).1 := by
  classical
  let Z := RawStoneSpace A
  let lift (y : Y) := observationRadon A hA (P y)
  let rad (y : Y) : Measure Z := (lift y).1.val
  let (y : Y) : IsFiniteMeasure (rad y) := (lift y).1.2
  obtain ⟨v,hv,hvs⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable hδ.ne'
    (fun _ : ℕ => (1 : ℝ≥0∞)) (by simp)
  let w (n : ℕ) := (v n : ℝ≥0∞)
  have hs : (∑' n, w n) < δ := by simpa only [w,one_mul] using hvs
  have hw (n) : 0 < w n := ENNReal.coe_pos.mpr (hv n)
  let D := A.Event × Y
  let ref (n : ℕ) (d : ∀ k < n, D) : Measure Z :=
    Measure.sum (fun k : Fin n => rad (d k.val k.isLt).2)
  have ht (n : ℕ) (d : ∀ k < n, D) : IsFiniteMeasure (ref n d) := by
    rw [show ref n d = Measure.sum (fun k : Fin n => rad (d k.val k.isLt).2) from rfl,Measure.sum_fintype]
    infer_instance
  have witness (n : ℕ) (d : ∀ k < n, D) :
      ∃ q : D, ref n d (rawStoneHat A q.1) < w n ∧ a < P q.2 q.1.1 := by
    let := ht n d
    obtain ⟨C,hC,y,hy⟩ := hSparse (ref n d) (w n) (hw n)
    exact ⟨⟨C,y⟩,hC,hy⟩
  let step (n : ℕ) (d : ∀ k < n, D) : D := Classical.choose (witness n d)
  let q (n : ℕ) : D := Nat.strongRecOn n step
  have hq (n : ℕ) : q n = step n (fun k _ => q k) := Nat.strongRecOn_eq step n
  let B (n) := rawStoneHat A (q n).1
  let ν (n) := lift (q n).2
  let tail (n : ℕ) := ⋃ j : ℕ, if n < j then B j else ∅
  let K (n : ℕ) := B n \ tail n
  have hB (n) : IsClopen (B n) := rawStoneHat_isClopen A _
  have htail (n) : IsOpen (tail n) := by
    apply isOpen_iUnion
    intro j
    split
    · exact (hB j).isOpen
    · exact isOpen_empty
  have hK (n) : IsCompact (K n) := ((hB n).isClosed.isCompact).diff (htail n)
  have hd : Pairwise (Function.onFun Disjoint K) := by
    have h (i j : ℕ) (hij : i < j) : Disjoint (K i) (K j) := by
      apply disjoint_left.mpr
      intro x hi hj
      apply hi.2
      refine mem_iUnion.mpr ⟨j,?_⟩
      rw [ite_eq_left hij]
      exact hj.1
    intro i j hij
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact h i j h'
    · exact (h j i h').symm
  have hsmall (i j : ℕ) (hij : i < j) : rad (q i).2 (B j) ≤ w j := by
    have hspec : ref j (fun k _ => q k) (B j) < w j := by
      change ref j (fun k _ => q k) (rawStoneHat A (q j).1) < w j
      rw [hq j]
      exact (Classical.choose_spec (witness j (fun k _ => q k))).1
    exact ((Measure.le_sum (fun k : Fin j => rad (q k.val).2) (⟨i,hij⟩ : Fin j)) (B j)).trans hspec.le
  have htSmall (n : ℕ) : rad (q n).2 (tail n) ≤ δ := by
    apply (measure_iUnion_le _).trans
    exact (ENNReal.tsum_le_tsum (fun j => by
      split
      · exact hsmall n j ‹_›
      · simp)).trans hs.le
  have hbig (n : ℕ) : a < (ν n).1.val (K n) + δ := by
    have hs' : a < rad (q n).2 (B n) := by
      rw [show rad (q n).2 (B n) = P (q n).2 (q n).1.1 from observationRadon_hat A hA _ _,
        hq n]
      exact (Classical.choose_spec (witness n (fun k _ => q k))).2
    have hsub : B n ⊆ K n ∪ tail n := by
      intro x hx
      by_cases h : x ∈ tail n
      · exact Or.inr h
      · exact Or.inl ⟨hx,h⟩
    exact hs'.trans_le ((measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (htSmall n))))
  obtain ⟨C,hC,hCb⟩ := disjointClopens_of_escapingCompacts A ν hm
    (fun n => (observationRadon_mass A hA _).le.trans (hM _)) K hK hd hδ hδf hgap hbig
  refine ⟨C,hC,fun n => ?_⟩
  obtain ⟨j,hj⟩ := hCb n
  rw [show (ν j).1.val (rawStoneHat A (C n)) = P (q j).2 (C n).1 from observationRadon_hat A hA _ _] at hj
  exact hj.trans_le (le_iSup (fun y => P y (C n).1) (q j).2)

#print axioms disjointObservationFamilies_from_sparse

end OriginalClopenDefect


/-- Finite deterministic substitute for Bernoulli thinning. The empty
choice bounds the price, and adding one unchosen cell bounds its newly
covered mass. Summing those inequalities gives the multiplicity gain. -/
theorem finiteActiveCover_price {I : Type*} [Fintype I]
    (μ : Measure X) [IsFiniteMeasure μ] {G : Set X} (hG : MeasurableSet G)
    (E : I → Set X) (hE : ∀ i, MeasurableSet (E i))
    (c : I → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞) (a : ℝ≥0∞) (ha : a ≠ ∞)
    (n : ℕ) (hm : ∀ x ∈ G, (n : ℝ≥0∞) ≤ ∑ i, (E i).indicator 1 x) :
    ∃ J : Finset I,
      a * (∑ j ∈ J, c j) ≤ μ G ∧
      (n : ℝ≥0∞) * μ (G \ ⋃ j ∈ J, E j) ≤ a * ∑ i, c i := by
  classical
  let U (J : Finset I) := ⋃ j ∈ J, E j
  let W (J : Finset I) := G \ U J
  let score (J : Finset I) := a * (∑ j ∈ J, c j) + μ (W J)
  have hU (J : Finset I) : MeasurableSet (U J) :=
    MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ => hE j))
  have hW (J : Finset I) : MeasurableSet (W J) := hG.diff (hU J)
  obtain ⟨J,_,hJ⟩ := Finset.exists_min_image (Finset.univ : Finset (Finset I)) score Finset.univ_nonempty
  have hmin (V : Finset I) : score J ≤ score V := hJ V (Finset.mem_univ _)
  refine ⟨J,?_,?_⟩
  · have h := hmin ∅
    have h0 : score ∅ = μ G := by simp [score,U,W]
    exact (le_self_add : a * (∑ j ∈ J,c j) ≤ score J).trans (h.trans_eq h0)
  have hgain (i : I) : μ (W J ∩ E i) ≤ a * c i := by
    by_cases hi : i ∈ J
    · have he : W J ∩ E i = ∅ := by
        ext x
        exact ⟨fun hx => hx.1.2 (mem_iUnion₂.mpr ⟨i,hi,hx.2⟩),False.elim⟩
      rw [he,measure_empty]
      exact bot_le
    · have he : U (insert i J) = E i ∪ U J := by
        simp only [U,Finset.mem_insert,iUnion_iUnion_eq_or_left]
      have hWe : W (insert i J) = W J \ E i := by
        rw [show W (insert i J) = G \ U (insert i J) from rfl,he]
        ext x
        simp only [Set.mem_sdiff,mem_union,not_or,W]
        tauto
      have hpart : μ (W J) = μ (W (insert i J)) + μ (W J ∩ E i) := by
        rw [hWe,← measure_union]
        · congr 1
          ext x
          simp only [Set.mem_sdiff,mem_inter_iff,mem_union]
          tauto
        · exact disjoint_left.mpr (fun _ hx hy => hx.2 hy.2)
        · exact (hW J).inter (hE i)
      have h := hmin (insert i J)
      change a * (∑ j ∈ J, c j) + μ (W J) ≤
        a * (∑ j ∈ insert i J, c j) + μ (W (insert i J)) at h
      rw [Finset.sum_insert hi,mul_add,hpart] at h
      have hf : a * (∑ j ∈ J, c j) + μ (W (insert i J)) ≠ ∞ := ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ha (ENNReal.sum_ne_top.mpr (fun j _ => hc j)),measure_ne_top _ _⟩
      apply (ENNReal.add_le_add_iff_left hf).mp
      convert h using 1 <;> ac_rfl
  have hmul : (n : ℝ≥0∞) * μ (W J) ≤ ∑ i, μ (W J ∩ E i) := by
    rw [← setLIntegral_const]
    have hf (i : I) : Measurable ((E i).indicator (1 : X → ℝ≥0∞)) :=
      measurable_const.indicator (hE i)
    have hsum : (∫⁻ x in W J, ∑ i, (E i).indicator (1 : X → ℝ≥0∞) x ∂μ) =
        ∑ i, μ (W J ∩ E i) := by
      rw [lintegral_finsetSum Finset.univ (fun i _ => hf i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [lintegral_indicator (hE i)]
      change (∫⁻ _ in E i, (1 : ℝ≥0∞) ∂μ.restrict (W J)) = _
      rw [setLIntegral_one,Measure.restrict_apply (hE i),inter_comm]
    rw [← hsum]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (hW J)] with x hx
    exact hm x hx.1
  exact hmul.trans ((Finset.sum_le_sum (fun i _ => hgain i)).trans_eq (Finset.mul_sum Finset.univ c a).symm)

#print axioms finiteActiveCover_price


section ActiveObservationPartitions

variable (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
variable (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
variable (A : ConcreteSetAlgebra S) (hA : ∀ C ∈ A.events, MeasurableSet C)

noncomputable def observationAvailability (u : A.Event) : Set X :=
  Classical.choose (conditionalAvailability_exists P hp μ hP (hA _ u.2))

omit [Nonempty Y] in
theorem observationAvailability_spec (u : A.Event) :
    ConditionalAvailability P p μ u.1 (observationAvailability P hp μ hP A hA u) :=
  Classical.choose_spec (conditionalAvailability_exists P hp μ hP (hA _ u.2))

include hFull in
private theorem observationAvailability_equivalent (u : A.Event) {B : Set X}
    (hB : ConditionalAvailability P p μ u.1 B) :
    B =ᵐ[μ] observationAvailability P hp μ hP A hA u := by
  let C := observationAvailability P hp μ hP A hA u
  have hC := observationAvailability_spec P hp μ hP A hA u
  obtain ⟨y,hy⟩ := hB.attains P hp μ hP hFull (hA _ u.2)
  obtain ⟨z,hz⟩ := hC.attains P hp μ hP hFull (hA _ u.2)
  have ha : μ.restrict B ≤ μ.restrict C := hy ▸ hC.upper y
  have hb : μ.restrict C ≤ μ.restrict B := hz ▸ hB.upper z
  apply ae_eq_set.mpr
  constructor
  · have h := ha Cᶜ
    rw [Measure.restrict_apply hC.measurable.compl,Measure.restrict_apply hC.measurable.compl,
      compl_inter_self,measure_empty,inter_comm,← Set.sdiff_eq] at h
    exact nonpos_iff_eq_zero.mp h
  · have h := hb Bᶜ
    rw [Measure.restrict_apply hB.measurable.compl,Measure.restrict_apply hB.measurable.compl,
      compl_inter_self,measure_empty,inter_comm,← Set.sdiff_eq] at h
    exact nonpos_iff_eq_zero.mp h

include hFull in
private theorem observationAvailability_union {I : Type*} [Countable I]
    (C : I → A.Event) {D : A.Event} (hD : D.1 = ⋃ i, (C i).1) :
    observationAvailability P hp μ hP A hA D =ᵐ[μ]
      ⋃ i, observationAvailability P hp μ hP A hA (C i) := by
  have h := observationAvailability_spec P hp μ hP A hA D
  rw [hD] at h
  exact ConditionalAvailability.iUnion P hp μ hP hFull _ _ (fun i => hA _ (C i).2)
    (fun i => observationAvailability_spec P hp μ hP A hA (C i)) h

omit [MeasurableSpace X] in
private theorem activeFinset_injective_count {I : Type*} [Fintype I] (E : I → Set X)
    {n : ℕ} {x : X} (f : Fin n → I) (hf : Function.Injective f) (hE : ∀ j, x ∈ E (f j)) :
    (n : ℝ≥0∞) ≤ ∑ i, (E i).indicator 1 x := by
  classical
  let J : Finset I := Finset.univ.image f
  have hJ : J.card = n := by
    rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]
  have he : (∑ i ∈ J, (E i).indicator (1 : X → ℝ≥0∞) x) = J.card := by
    calc
      _ = ∑ _ ∈ J, (1 : ℝ≥0∞) := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
        rw [Set.indicator_of_mem (hE j),Pi.one_apply]
      _ = _ := by simp
  rw [← hJ,← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)

include hFull in
theorem finiteBooleanPartitions_cover_infinitePatch
    {U R : Set X} (hU : MeasurableSet U) (hUR : U ⊆ R) {n : ℕ}
    (hRank : ObservationRankLevel P p μ A.events n R) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (s : Finset A.Event) (G : Set X), G ⊆ U ∧ MeasurableSet G ∧ μ (U \ G) < ε ∧
      ∀ x ∈ G, (n : ℝ≥0∞) ≤ ∑ t : s → Bool,
        (observationAvailability P hp μ hP A hA (rawStonePatternCell A s t)).indicator 1 x := by
  classical
  let Av := observationAvailability P hp μ hP A hA
  let I := {C : Fin n → A.Event // Pairwise (fun i j => Disjoint (C i).1 (C j).1)}
  let V (i : I) := ⋂ j, Av (i.val j)
  have hV (i : I) : MeasurableSet (V i) := MeasurableSet.iInter (fun j =>
    (observationAvailability_spec P hp μ hP A hA (i.val j)).measurable)
  obtain ⟨J,hJ,hcov⟩ := finiteMeasure_countable_essential_cover μ V hV
  let : Countable J := hJ.to_subtype
  let W := ⋃ j : J, V j.1
  have hW : MeasurableSet W := MeasurableSet.iUnion (fun j => hV j.1)
  have hcover : μ (U \ W) = 0 := by
    by_contra hn
    let B := U \ W
    have hB : MeasurableSet B := hU.diff hW
    have hBR : B ∩ R = B := inter_eq_left.mpr (sdiff_subset.trans hUR)
    have h := (hRank.2 B hB).mp (by rw [hBR]; exact bot_lt_iff_ne_bot.mpr hn)
    obtain ⟨C,hC,hd,E,hE,hpos⟩ := (rankObservedOn_iff_activeIntersection P hp μ hP hFull hA hB n).mp h
    let i : I := ⟨fun j => ⟨C j,hC j⟩,hd⟩
    have he (j : Fin n) : E j =ᵐ[μ] Av (i.val j) :=
      observationAvailability_equivalent P hp μ hP hFull A hA _ (hE j)
    have heq : B ∩ (⋂ j, E j) =ᵐ[μ] B ∩ V i := by
      filter_upwards [ae_all_iff.mpr he] with x hx
      simp only [mem_inter_iff,mem_iInter,V]
      exact propext (and_congr_right (fun _ => forall_congr' (fun j => Iff.of_eq (hx j))))
    have hsub : B ∩ V i ⊆ V i \ W := by
      intro x hx
      exact ⟨hx.2,hx.1.2⟩
    have hz : μ (B ∩ V i) = 0 := measure_mono_null hsub (hcov i)
    exact hpos.ne' ((measure_congr heq).trans hz)
  let M (F : Finset J) := U ∩ (⋃ j ∈ F, V j.1)
  have hM (F : Finset J) : MeasurableSet (M F) :=
    hU.inter (MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ => hV j.1)))
  have hMo : Monotone M := by
    intro i j hij x hx
    obtain ⟨k,hk,hx'⟩ := mem_iUnion₂.mp hx.2
    exact ⟨hx.1,mem_iUnion₂.mpr ⟨k,hij hk,hx'⟩⟩
  have hMU : (⋃ F : Finset J, M F) = U ∩ W := by
    ext x
    constructor
    · intro hx
      obtain ⟨F,hx⟩ := mem_iUnion.mp hx
      obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp hx.2
      exact ⟨hx.1,mem_iUnion.mpr ⟨j,hj⟩⟩
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx.2
      exact mem_iUnion.mpr ⟨{j},hx.1,mem_iUnion₂.mpr ⟨j,Finset.mem_singleton_self _,hj⟩⟩
  have hMU' : μ (⋃ F : Finset J, M F) = μ U := by
    rw [hMU]
    have hAE : U ∩ W =ᵐ[μ] U := by
      apply ae_eq_set.mpr
      have h₁ : (U ∩ W) \ U = ∅ := by
        ext x
        exact ⟨fun h => h.2 h.1.1,False.elim⟩
      have h₂ : U \ (U ∩ W) = U \ W := by ext; simp [Set.mem_sdiff]
      rw [h₁,h₂,measure_empty]
      exact ⟨rfl,hcover⟩
    exact measure_congr hAE
  obtain ⟨F,hF⟩ : ∃ F : Finset J, μ (U \ M F) < ε := by
    by_contra hn
    have hg (F : Finset J) : μ (M F) + ε ≤ μ U := by
      have hUF : M F ∪ (U \ M F) = U := by
        ext x
        constructor
        · exact fun h => h.elim And.left And.left
        · intro h
          by_cases hx : x ∈ M F
          · exact Or.inl hx
          · exact Or.inr ⟨h,hx⟩
      rw [← hUF,measure_union (disjoint_left.mpr fun _ hx hy => hy.2 hx) (hU.diff (hM F))]
      exact add_le_add le_rfl (le_of_not_gt (fun h => hn ⟨F,h⟩))
    have hh : μ U + ε ≤ μ U := by
      conv_lhs => rw [← hMU',hMo.measure_iUnion,ENNReal.iSup_add]
      exact iSup_le hg
    exact (not_le_of_gt (ENNReal.lt_add_right (measure_ne_top _ _) hε.ne')) hh
  let s : Finset A.Event := F.biUnion (fun j => Finset.univ.image (fun i => j.1.val i))
  let c (t : s → Bool) := rawStonePatternCell A s t
  have hmem (j : F) (k : Fin n) : j.1.1.val k ∈ s :=
    Finset.mem_biUnion.mpr ⟨j.1,j.2,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩
  let u (j : F) (k : Fin n) : s := ⟨j.1.1.val k,hmem j k⟩
  have hx (j : F) (k : Fin n) : Av (j.1.1.val k) =ᵐ[μ] ⋃ t : {t : s → Bool // t (u j k) = true}, Av (c t.1) := by
    apply observationAvailability_union P hp μ hP hFull A hA
    have he := rawStonePatternCells_select s (u j k)
    rw [← he]
    ext x
    simp only [mem_iUnion,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨t,ht,hx⟩
      exact ⟨⟨t,ht⟩,hx⟩
    · rintro ⟨t,ht⟩
      exact ⟨t.1,t.2,ht⟩
  have hvalid (t : s → Bool) : ∀ᵐ x ∂μ, x ∈ Av (c t) → (c t).1 ≠ ∅ := by
    by_cases ht : (c t).1 = ∅
    · obtain ⟨ρ,hρ,hz⟩ := (observationAvailability_spec P hp μ hP A hA (c t)).realize
      rw [ht,compl_empty,Measure.measure_univ_eq_zero] at hz
      have hmass : μ (Av (c t)) = 0 := by
        have hm := congrArg (fun ν : Measure X => ν univ) hρ.2
        rw [hz,Measure.map_zero,Measure.coe_zero,Pi.zero_apply,
          Measure.restrict_apply MeasurableSet.univ,univ_inter] at hm
        exact hm.symm
      have h0 : ∀ᵐ x ∂μ, x ∉ Av (c t) := by
        apply ae_iff.mpr
        rw [show {x | ¬ ¬ x ∈ Av (c t)} = Av (c t) by ext; simp]
        exact hmass
      filter_upwards [h0] with x hx hxp
      exact False.elim (hx hxp)
    · exact Eventually.of_forall (fun _ _ => ht)
  have ha : ∀ᵐ x ∂μ, x ∈ M F → (n : ℝ≥0∞) ≤ ∑ t : s → Bool, (Av (c t)).indicator 1 x := by
    filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (hx j)),ae_all_iff.mpr hvalid] with x hh hvx hxx
    obtain ⟨j,hj,hVj⟩ := mem_iUnion₂.mp hxx.2
    let j' : F := ⟨j,hj⟩
    have hh' (k : Fin n) : ∃ t : s → Bool, t (u j' k) = true ∧ x ∈ Av (c t) := by
      have hk : x ∈ Av (j.1.val k) := mem_iInter.mp hVj k
      obtain ⟨t,ht⟩ := mem_iUnion.mp ((Iff.of_eq (hh j' k)).mp hk)
      exact ⟨t.1,t.2,ht⟩
    choose f hbit hf using hh'
    have hjinj : Function.Injective f := by
      intro k l he
      by_contra hn
      have hsub (a : Fin n) : (c (f a)).1 ⊆ (j.1.val a).1 := by
        rw [← rawStonePatternCells_select s (u j' a)]
        intro y hy
        exact mem_iUnion₂.mpr ⟨f a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbit a⟩,hy⟩
      have hz : (c (f k)).1 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact disjoint_left.mp (j.1.2 hn) (hsub k hy) (hsub l (he ▸ hy))
      exact hvx (f k) (hf k) hz
    exact activeFinset_injective_count (fun t => Av (c t)) f hjinj hf
  let G := M F ∩ {x | (n : ℝ≥0∞) ≤ ∑ t : s → Bool, (Av (c t)).indicator 1 x}
  have hmG : MeasurableSet G := (hM F).inter (measurableSet_le measurable_const
    (Finset.measurable_sum _ (fun t _ =>
      measurable_const.indicator (observationAvailability_spec P hp μ hP A hA (c t)).measurable)))
  have he : G =ᵐ[μ] M F := by
    filter_upwards [ha] with x hx
    exact propext ⟨And.left,fun h => ⟨h,hx h⟩⟩
  refine ⟨s,G,inter_subset_left.trans inter_subset_left,hmG,?_ ,fun _ hx => hx.2⟩
  have hD : U \ G =ᵐ[μ] U \ M F := by
    filter_upwards [he] with x hx
    exact propext (and_congr_right (fun _ => not_congr (Iff.of_eq hx)))
  exact (measure_congr hD).trans_lt hF

end ActiveObservationPartitions


section ExactSparseObservationReadout

local instance sparseStoneBorel (A : ConcreteSetAlgebra S) : MeasurableSpace (RawStoneSpace A) :=
  borel _
local instance sparseStoneBorelSpace (A : ConcreteSetAlgebra S) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩

/-- Exact small-reference observation using a finite penalty minimum, not
random thinning. The only sets output are in the original Boolean algebra. -/
theorem sparseHighCapacity_of_infiniteObservationRanks
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (A : ConcreteSetAlgebra S) (hA : ∀ C ∈ A.events, MeasurableSet C)
    {R : ℕ → Set X} (hR : ∀ n, ObservationRankLevel P p μ A.events n (R n))
    {r : ℝ≥0∞} (hr : r < μ (⋂ n, R n)) :
    SparseHighCapacity A P r := by
  classical
  intro τ hτ ε hε
  let U := ⋂ n, R n
  have hU : MeasurableSet U := MeasurableSet.iInter (fun n => (hR n).1)
  let δ := (μ U - r) / 2
  have hD : 0 < δ := by
    apply ENNReal.div_pos_iff.mpr
    exact ⟨(tsub_pos_iff_lt.mpr hr).ne',ENNReal.ofNat_ne_top⟩
  have hDf : δ ≠ ∞ := ENNReal.div_ne_top
    (ne_top_of_le_ne_top (measure_ne_top μ U) tsub_le_self) two_ne_zero
  have hDU : r+δ+δ = μ U := by
    rw [add_assoc,show δ+δ = μ U-r from ENNReal.add_halves _]
    exact add_tsub_cancel_of_le hr.le
  let ε' := min ε 1
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  have hε'f : ε' ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  let a := (μ U+1) / ε'
  have ha : a ≠ ∞ := ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.one_ne_top⟩) hε'.ne'
  have haε : a * ε' = μ U+1 := ENNReal.div_mul_cancel hε'.ne' hε'f
  have hfin : (a * τ univ) / δ ≠ ∞ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top ha (measure_ne_top _ _)) hD.ne'
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hfin
  have hn' : a * τ univ < (n : ℝ≥0∞) * δ :=
    (ENNReal.div_lt_iff (Or.inl hD.ne') (Or.inl hDf)).mp hn
  obtain ⟨s,G,hGU,hG,hGbig,hAct⟩ := finiteBooleanPartitions_cover_infinitePatch P hp μ hP hFull A hA
    hU (iInter_subset R n) (hR n) hD
  let I := s → Bool
  let C (i : I) := rawStonePatternCell A s i
  let E (i : I) := observationAvailability P hp μ hP A hA (C i)
  let c (i : I) := τ (rawStoneHat A (C i))
  have hc (i : I) : c i ≠ ∞ := measure_ne_top _ _
  have hEb (i : I) : MeasurableSet (E i) := (observationAvailability_spec P hp μ hP A hA (C i)).measurable
  have hcd : Pairwise (fun i j => Disjoint (rawStoneHat A (C i)) (rawStoneHat A (C j))) := by
    intro i j hij
    have h := (rawStoneHat_order_iff A (C i) ⟨(C j).1ᶜ,A.compl_mem (C j).2⟩).mpr
      (fun x hx hy => disjoint_left.mp (rawStonePatternCells_disjoint s hij) hx hy)
    rw [rawStoneHat_compl] at h
    exact disjoint_left.mpr (fun _ hx hy => h hx hy)
  have hadd (J : Finset I) (u : A.Event) (he : u.1 = ⋃ i ∈ J, (C i).1) :
      τ (rawStoneHat A u) = ∑ i ∈ J, c i := by
    have hu : u = ⟨⋃ i ∈ J, (C i).1,A.biUnion_mem J C⟩ := Subtype.ext he
    rw [hu,rawStoneHat_biUnion]
    exact measure_biUnion_finset (fun i _ j _ hij => hcd hij)
      (fun i _ => (rawStoneHat_isClopen A (C i)).isClosed.measurableSet)
  have hcTotal : (∑ i, c i) = τ univ := by
    rw [← hadd Finset.univ ⟨univ,A.univ_mem⟩ (rawStonePatternCells_union s).symm,rawStoneHat_univ]
  obtain ⟨J,hcost,hgain⟩ := finiteActiveCover_price μ hG E hEb c hc a ha n hAct
  let H : Set X := ⋃ j ∈ J, E j
  let u : A.Event := ⟨⋃ i ∈ J, (C i).1,A.biUnion_mem J C⟩
  have hH : MeasurableSet H := MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ => hEb j))
  have hcost' : τ (rawStoneHat A u) < ε := by
    rw [hadd J u rfl]
    by_contra! h
    have hle : a * ε' ≤ a * ∑ i ∈ J, c i :=
      mul_le_mul_of_nonneg_left ((min_le_left ε 1).trans h) (bot_le (a := a))
    rw [haε] at hle
    exact (not_le_of_gt (ENNReal.lt_add_right (measure_ne_top μ U) one_ne_zero))
      ((hle.trans hcost).trans (measure_mono hGU))
  have hgain' : μ (G \ H) < δ := by
    by_contra! h
    rw [hcTotal] at hgain
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left h bot_le).trans hgain)) hn'
  have hmiss : μ (U \ H) ≤ μ (U \ G) + μ (G \ H) := by
    refine (measure_mono (show U \ H ⊆ (U \ G) ∪ (G \ H) from ?_)).trans (measure_union_le _ _)
    intro x hx
    by_cases h : x ∈ G
    · exact Or.inr ⟨h,hx.2⟩
    · exact Or.inl ⟨hx.1,h⟩
  have hmiss' : μ (U \ H) < δ+δ := hmiss.trans_lt (ENNReal.add_lt_add hGbig hgain')
  have hHbig : r < μ H := by
    by_contra! hh
    have he : (U ∩ H) ∪ (U \ H) = U := by
      ext x
      simp only [mem_union,mem_inter_iff,Set.mem_sdiff]
      tauto
    have hUle : μ U ≤ μ H + μ (U \ H) := by
      conv_lhs => rw [← he]
      exact (measure_union_le _ _).trans (add_le_add (measure_mono inter_subset_right) le_rfl)
    have hrfin : r ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μ U) hr.le
    have hi : μ H + μ (U \ H) < r + (δ+δ) := by
      exact (add_le_add hh le_rfl).trans_lt (ENNReal.add_lt_add_left hrfin hmiss')
    rw [← add_assoc,hDU] at hi
    exact (not_lt_of_ge hUle) hi
  have hAu : observationAvailability P hp μ hP A hA u =ᵐ[μ] H := by
    have he₁ : u.1 = ⋃ j : J, (C j.1).1 := by
      ext x
      simp only [u,mem_iUnion]
      exact ⟨fun ⟨j,hj,hx⟩ => ⟨⟨j,hj⟩,hx⟩,fun ⟨j,hx⟩ => ⟨j.1,j.2,hx⟩⟩
    have he₂ : H = ⋃ j : J, E j.1 := by
      ext x
      simp only [H,mem_iUnion]
      exact ⟨fun ⟨j,hj,hx⟩ => ⟨⟨j,hj⟩,hx⟩,fun ⟨j,hx⟩ => ⟨j.1,j.2,hx⟩⟩
    rw [he₂]
    exact observationAvailability_union P hp μ hP hFull A hA (fun j : J => C j.1) he₁
  obtain ⟨_,y,hy⟩ := observationCapacity_eq_available P hp μ hP hFull (hA _ u.2)
    (observationAvailability_spec P hp μ hP A hA u)
  exact ⟨u,hcost',y,(hy.trans (measure_congr hAu)).symm ▸ hHbig⟩

#print axioms sparseHighCapacity_of_infiniteObservationRanks

end ExactSparseObservationReadout

def DisjointObservationSequence (A : ConcreteSetAlgebra S) :=
  {C : ℕ → A.Event // Pairwise (fun i j => Disjoint (C i).1 (C j).1)}

theorem disjointObservations_sequence_above
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (A : ConcreteSetAlgebra S) (hA : ∀ C ∈ A.events, MeasurableSet C)
    {R : ℕ → Set X} (hR : ∀ n, ObservationRankLevel P p μ A.events n (R n))
    {r : ℝ≥0∞} (hr : r < μ (⋂ n, R n)) :
    ∃ C : DisjointObservationSequence A, ∀ n, r < observationCapacity P (C.1 n).1 := by
  obtain ⟨a,hra,haU⟩ := exists_between hr
  let δ := (a-r)/2
  have hδ : 0 < δ := ENNReal.div_pos_iff.mpr
    ⟨(tsub_pos_iff_lt.mpr hra).ne',ENNReal.ofNat_ne_top⟩
  have hδf : δ ≠ ∞ := ENNReal.div_ne_top (ne_top_of_le_ne_top
    (ne_top_of_le_ne_top (measure_ne_top μ _) haU.le) tsub_le_self) two_ne_zero
  have hgap : r+δ+δ ≤ a := by
    rw [add_assoc,show δ+δ = a-r from ENNReal.add_halves _,add_tsub_cancel_of_le hra.le]
  have hm (y : Y) : P y univ ≤ μ univ := by
    rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,hP]
  obtain ⟨C,hC,hCb⟩ := disjointObservationFamilies_from_sparse A hA P
    (measure_ne_top μ univ) hm hδ hδf hgap
    (sparseHighCapacity_of_infiniteObservationRanks P hp μ hP hFull A hA hR haU)
  exact ⟨⟨C,hC⟩,hCb⟩

theorem disjointObservations_capacity_exact
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (A : ConcreteSetAlgebra S) (hA : ∀ C ∈ A.events, MeasurableSet C)
    (hGen : ‹MeasurableSpace S› = MeasurableSpace.generateFrom (observationGenerators p A.events) ∨
      (∀ y C, MeasurableSet C → ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ Q, MeasurableSet[MeasurableSpace.generateFrom (observationGenerators p A.events)] Q ∧
          P y (Q ∆ C) < ε)) :
    ∃ R : ℕ → Set X, Antitone R ∧
      (∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
      Nonempty (PositiveSimplexNormalForm P p μ (⋃ n, R n \ R (n+1))
        (fun j => (⋃ n, R n \ R (n+1)) ∩ R (j+1))) ∧
      (∀ n, ObservationRankLevel P p μ A.events n (R n)) ∧
      (⨆ C : DisjointObservationSequence A, liminf (fun j => observationCapacity P (C.1 j).1) atTop) =
        μ (⋂ n, R n) ∧
      (⨆ C : DisjointObservationSequence A, limsup (fun j => observationCapacity P (C.1 j).1) atTop) =
        μ (⋂ n, R n) := by
  obtain ⟨R,hAnti,hR,⟨z⟩⟩ := finiteSimplex_positive P hp μ hP hFull
  have hAlgebra : IsSetAlgebra A.events := ⟨A.empty_mem,A.compl_mem,A.union_mem⟩
  have hAR (n : ℕ) : ObservationRankLevel P p μ A.events n (R n) := by
    obtain ⟨V,hV,hV'⟩ := rankGenerating_observations_literal P hp μ hP hFull hAlgebra hA hGen n
    refine ⟨(hR n).1,fun B hB => ?_⟩
    rw [(hR n).2 B hB,← hV'.2 B hB,hV.2 B hB]
  have hUpper (C : DisjointObservationSequence A) :
      limsup (fun j => observationCapacity P (C.1 j).1) atTop ≤ μ (⋂ n, R n) :=
    observationCapacity_limsup_le_infinite P hp μ hP hAnti hR z _
      (fun j => hA _ (C.1 j).2) C.2
  have hLower : μ (⋂ n, R n) ≤
      ⨆ C : DisjointObservationSequence A, liminf (fun j => observationCapacity P (C.1 j).1) atTop := by
    by_contra! hh
    obtain ⟨r,hrS,hr⟩ := exists_between hh
    obtain ⟨C,hCb⟩ := disjointObservations_sequence_above P hp μ hP hFull A hA hAR hr
    have hl : r ≤ liminf (fun j => observationCapacity P (C.1 j).1) atTop :=
      le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall (fun n => (hCb n).le))
    exact (not_le_of_gt hrS) (hl.trans (le_iSup
      (fun C : DisjointObservationSequence A => liminf (fun j => observationCapacity P (C.1 j).1) atTop) C))
  have hcompare (C : DisjointObservationSequence A) :
      liminf (fun j => observationCapacity P (C.1 j).1) atTop ≤
      limsup (fun j => observationCapacity P (C.1 j).1) atTop := liminf_le_limsup
  exact ⟨R,hAnti,hR,⟨z⟩,hAR,le_antisymm (iSup_le fun C => (hcompare C).trans (hUpper C)) hLower,
    le_antisymm (iSup_le hUpper) (hLower.trans (iSup_mono hcompare))⟩

#print axioms disjointObservations_capacity_exact


section PhysicalCompactnessOfRankHeads

open TopologicalSpace
local instance physicalStoneBorel (A : ConcreteSetAlgebra S) : MeasurableSpace (RawStoneSpace A) :=
  borel _
local instance physicalStoneBorelSpace (A : ConcreteSetAlgebra S) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩

local notation "B₀" => measurableConcreteSetAlgebra S
local notation "Z₀" => RawStoneSpace (measurableConcreteSetAlgebra S)

noncomputable def physicalStoneRadon (ν : Measure S) [IsFiniteMeasure ν] :
    CompactRadonFiniteMeasure Z₀ :=
  observationRadon B₀ (fun _ h => h) ν

/-- Convert a charge controlled by a sequence of genuinely countably
additive references up to scalar errors tending to zero. -/
theorem rawCharge_toMeasure_of_rankTail (d : FinitePositiveEventCharge B₀)
    (τ : ℕ → Measure S) [∀ n, IsFiniteMeasure (τ n)]
    (e : ℕ → ℝ≥0∞) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n U, d.value U ≤ τ n U.1 + e n) :
    RawChargeCountablyAdditive d := by
  classical
  have hemptyTail (D : ℕ → (B₀ : ConcreteSetAlgebra S).Event) (hD : Antitone (fun n => (D n).1))
      (hend : (⋂ n, (D n).1) = ∅) : Tendsto (fun n => d.value (D n)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun x hx => (not_lt_of_ge bot_le hx).elim,fun x hx => ?_⟩
    let ε := x/2
    have hε : 0 < ε := ENNReal.div_pos_iff.mpr ⟨hx.ne',ENNReal.ofNat_ne_top⟩
    obtain ⟨N,hN⟩ := ((tendsto_order.mp he).2 ε hε).exists
    have ht := tendsto_measure_iInter_atTop (μ := τ N)
      (fun n => (show MeasurableSet (D n).1 from (D n).2).nullMeasurableSet) hD
      ⟨0,measure_ne_top _ _⟩
    rw [hend,measure_empty] at ht
    filter_upwards [(tendsto_order.mp ht).2 ε hε] with n hn
    have h' := ENNReal.add_lt_add hn hN
    rw [show ε+ε = x from ENNReal.add_halves x] at h'
    exact (h N (D n)).trans_lt h'
  let f (C : Set S) (hC : MeasurableSet C) := d.value ⟨C,hC⟩
  have f0 : f ∅ MeasurableSet.empty = 0 := d.empty
  have fadd {C : ℕ → Set S} (hC : ∀ j, MeasurableSet (C j))
      (hd : Pairwise (Function.onFun Disjoint C)) :
      f (⋃ j, C j) (MeasurableSet.iUnion hC) = ∑' j, f (C j) (hC j) := by
    let U : (B₀ : ConcreteSetAlgebra S).Event := ⟨⋃ j, C j,MeasurableSet.iUnion hC⟩
    let V (n : ℕ) : (B₀ : ConcreteSetAlgebra S).Event :=
      ⟨⋃ j ∈ Finset.range n, C j,(B₀ : ConcreteSetAlgebra S).biUnion_mem _ (fun j => ⟨C j,hC j⟩)⟩
    let W (n : ℕ) : (B₀ : ConcreteSetAlgebra S).Event := ⟨U.1 \ (V n).1,
      (show MeasurableSet U.1 from U.2).diff (V n).2⟩
    have hwAnti : Antitone (fun n => (W n).1) := by
      intro i j hij x hx
      refine ⟨hx.1,fun h => hx.2 ?_⟩
      obtain ⟨k,hk,hx'⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hij),hx'⟩
    have hwEmpty : (⋂ n, (W n).1) = ∅ := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp (mem_iInter.mp hx 0).1
        exact (mem_iInter.mp hx (i+1)).2 (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_self _),hi⟩)
      · exact False.elim
    have hw0 := hemptyTail W hwAnti hwEmpty
    have hsum (n : ℕ) : d.value (V n) = ∑ j ∈ Finset.range n, f (C j) (hC j) :=
      d.biUnion_sum (Finset.range n) (fun j => ⟨C j,hC j⟩) (fun i _ j _ hij => hd hij)
    have heq (n : ℕ) : d.value U = (∑ j ∈ Finset.range n, f (C j) (hC j)) + d.value (W n) := by
      rw [← hsum]
      have hs : (V n).1 ⊆ U.1 := iUnion₂_subset (fun j _ => subset_iUnion C j)
      have hset : (V n).1 ∪ (W n).1 = U.1 := by
        ext x
        exact ⟨fun hx => hx.elim (fun h => hs h) And.left,fun hx =>
          if hv : x ∈ (V n).1 then Or.inl hv else Or.inr ⟨hx,hv⟩⟩
      have hset' : (⟨(V n).1 ∪ (W n).1,(B₀ : ConcreteSetAlgebra S).union_mem (V n).2 (W n).2⟩ : (B₀ : ConcreteSetAlgebra S).Event) = U :=
        Subtype.ext hset
      have hdis : Disjoint (V n).1 (W n).1 := disjoint_left.mpr (fun _ hx hy => hy.2 hx)
      have he' := d.add_disjoint (V n) (W n) hdis
      rwa [hset'] at he'
    have hlim := (ENNReal.tendsto_nat_tsum (fun j => f (C j) (hC j))).add hw0
    rw [add_zero] at hlim
    have hconst : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, f (C j) (hC j)) + d.value (W n))
        atTop (𝓝 (d.value U)) := by
      simpa only [← heq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => d.value U) atTop (𝓝 (d.value U)))
    exact tendsto_nhds_unique hconst hlim
  refine ⟨Measure.ofMeasurable f f0 (fun _ hC hd => fadd hC hd),fun U => ?_⟩
  exact Measure.ofMeasurable_apply U.1 U.2

/-- A compact body specified exclusively by its actual raw measurable
clopens: base equality and countably many finite rank head controls. -/
def rankHeadStoneBody {p : S → X} (hp : Measurable p) (μ : Measure X)
    (R : ℕ → Set X) (hR : ∀ n, MeasurableSet (R n))
    (τ : ℕ → Measure S) : Set (CompactRadonFiniteMeasure Z₀) :=
  {ξ | (∀ (E : Set X) (hE : MeasurableSet E),
      ξ.1.val (rawStoneHat B₀ ⟨p ⁻¹' E,hp hE⟩) = μ E) ∧
    ∀ (n : ℕ) (D : (B₀ : ConcreteSetAlgebra S).Event),
      ξ.1.val (rawStoneHat B₀ ⟨D.1 ∩ p ⁻¹' (R (n+1))ᶜ,(show MeasurableSet D.1 from D.2).inter
        (hp (hR (n+1)).compl)⟩) ≤ τ n D.1}

theorem rankHeadStoneBody_compact {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (R : ℕ → Set X) (hR : ∀ n, MeasurableSet (R n))
    (τ : ℕ → Measure S) [∀ n, IsFiniteMeasure (τ n)] :
    IsCompact (rankHeadStoneBody hp μ R hR τ) := by
  let K := rankHeadStoneBody hp μ R hR τ
  apply (compactRadon_budget_isCompact (S := Z₀) (μ univ) (measure_ne_top _ _)).of_isClosed_subset
  · let C (E : Set X) (hE : MeasurableSet E) : Set (CompactRadonFiniteMeasure Z₀) :=
      {ξ | ξ.1.val.real (rawStoneHat B₀ ⟨p ⁻¹' E,hp hE⟩) = μ.real E}
    let D (n : ℕ) (F : (B₀ : ConcreteSetAlgebra S).Event) : Set (CompactRadonFiniteMeasure Z₀) :=
      {ξ | ξ.1.val.real (rawStoneHat B₀ ⟨F.1 ∩ p ⁻¹' (R (n+1))ᶜ,(show MeasurableSet F.1 from F.2).inter
        (hp (hR (n+1)).compl)⟩) ≤ (τ n).real F.1}
    have he : K = (⋂ E, ⋂ hE : MeasurableSet E, C E hE) ∩ ⋂ n, ⋂ F, D n F := by
      ext ξ
      let : IsFiniteMeasure ξ.1.val := ξ.1.2
      simp only [K,rankHeadStoneBody,C,D,mem_ofPred_eq,mem_inter_iff,mem_iInter,measureReal_def]
      apply and_congr
      · exact forall_congr' (fun E => forall_congr' (fun _ =>
          (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).symm))
      · exact forall_congr' (fun n => forall_congr' (fun _ =>
          (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).symm))
    change IsClosed K
    rw [he]
    exact (isClosed_iInter (fun E => isClosed_iInter (fun hE =>
      isClosed_eq (rawStone_continuous_hatValue (A := B₀) ⟨p ⁻¹' E,hp hE⟩) continuous_const))).inter
      (isClosed_iInter (fun n => isClosed_iInter (fun F =>
        isClosed_le (rawStone_continuous_hatValue (A := B₀) ⟨F.1 ∩ p ⁻¹' (R (n+1))ᶜ,
           (show MeasurableSet F.1 from F.2).inter (hp (hR (n+1)).compl)⟩) continuous_const)))
  · intro ξ hξ
    have h := hξ.1 univ MeasurableSet.univ
    have he : (⟨p ⁻¹' (univ : Set X),hp MeasurableSet.univ⟩ : (B₀ : ConcreteSetAlgebra S).Event) =
        ⟨univ,(B₀ : ConcreteSetAlgebra S).univ_mem⟩ := Subtype.ext preimage_univ
    rw [he,rawStoneHat_univ] at h
    exact h.le

theorem rankHeadStoneBody_native_exact
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ → Set X} (hR : ∀ n, MeasurableSet (R n))
    (τ : ∀ n : ℕ, RankHeadControl P p μ R n)
    (htail : Tendsto (fun n => μ (R (n+1))) atTop (𝓝 0)) :
    rankHeadStoneBody hp μ R hR (fun n => (τ n).controller) =
      range (fun y => physicalStoneRadon (P y)) := by
  classical
  ext ξ
  constructor
  · intro hξ
    let d := radonRawCharge ξ
    let e (n : ℕ) := μ (R (n+1))
    let a (n : ℕ) := (τ n).controller
    let (n : ℕ) : IsFiniteMeasure (a n) := (τ n).finite
    have hcontrol (n : ℕ) (F : (B₀ : ConcreteSetAlgebra S).Event) : d.value F ≤ a n F.1 + e n := by
      let B : (B₀ : ConcreteSetAlgebra S).Event := ⟨p ⁻¹' R (n+1),hp (hR (n+1))⟩
      let C : (B₀ : ConcreteSetAlgebra S).Event := ⟨F.1 ∩ B.1ᶜ,(B₀ : ConcreteSetAlgebra S).inter_mem F.2 ((B₀ : ConcreteSetAlgebra S).compl_mem B.2)⟩
      let D : (B₀ : ConcreteSetAlgebra S).Event := ⟨F.1 ∩ B.1,(B₀ : ConcreteSetAlgebra S).inter_mem F.2 B.2⟩
      have hd : Disjoint C.1 D.1 := disjoint_left.mpr (fun _ x y => x.2 y.2)
      have he : (⟨C.1 ∪ D.1,(B₀ : ConcreteSetAlgebra S).union_mem C.2 D.2⟩ : (B₀ : ConcreteSetAlgebra S).Event) = F := by
        apply Subtype.ext
        ext x
        simp only [C,D,mem_union,mem_inter_iff,mem_compl_iff]
        tauto
      have hadd := d.add_disjoint C D hd
      rw [he] at hadd
      rw [hadd]
      apply add_le_add
      · exact hξ.2 n F
      · exact (d.mono (show D.1 ⊆ B.1 from inter_subset_right)).trans_eq (hξ.1 _ (hR (n+1)))
    obtain ⟨ν,hν⟩ := rawCharge_toMeasure_of_rankTail d a e htail hcontrol
    have hmap : ν.map p = μ := by
      ext E hE
      rw [Measure.map_apply hp hE]
      exact (hν ⟨p ⁻¹' E,hp hE⟩).trans (hξ.1 E hE)
    let : IsFiniteMeasure ν := measure_solidHull_finite hp hmap.le
    have hνa : ν ≪ Measure.sum a := by
      apply Measure.AbsolutelyContinuous.mk
      intro F hF hf
      rw [Measure.sum_apply _ hF] at hf
      have hh (n : ℕ) : ν F ≤ e n := by
        rw [hν ⟨F,hF⟩]
        have he := hcontrol n ⟨F,hF⟩
        rw [ENNReal.tsum_eq_zero.mp hf n,zero_add] at he
        exact he
      exact nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htail
        (Eventually.of_forall hh))
    have hνgen : CountablyGeneratedAC P ν :=
      (CountablyGeneratedAC.sum (fun n => (τ n).in_band)).trans_ac hνa
    obtain ⟨y,hy⟩ := hFull ν hνgen hmap
    refine ⟨y,?_⟩
    have he : observationCharge B₀ (fun _ h => h) (P y) = d := by
      apply FinitePositiveEventCharge.ext_value
      intro U
      exact (congrArg (fun v : Measure S => v U.1) hy).trans (hν U)
    change rawChargeRadon (observationCharge B₀ (fun _ h => h) (P y)) = ξ
    rw [he,rawChargeRadon_of_radonRawCharge]
  · rintro ⟨y,rfl⟩
    refine ⟨fun E hE => ?_,fun n F => ?_⟩
    · exact (observationRadon_hat B₀ (fun _ h => h) (P y) ⟨p ⁻¹' E,hp hE⟩).trans
        ((Measure.map_apply hp hE).symm.trans (congrArg (fun ν : Measure X => ν E) (hP y)))
    · let E : (B₀ : ConcreteSetAlgebra S).Event :=
        ⟨F.1 ∩ p ⁻¹' (R (n+1))ᶜ,(show MeasurableSet F.1 from F.2).inter (hp (hR (n+1)).compl)⟩
      have hev : (physicalStoneRadon (P y)).1.val (rawStoneHat B₀ E) = P y E.1 :=
        observationRadon_hat B₀ (fun _ h => h) (P y) E
      change (physicalStoneRadon (P y)).1.val (rawStoneHat B₀ E) ≤ (τ n).controller F.1
      rw [hev]
      exact (Measure.restrict_apply F.2).symm.trans_le ((τ n).dominates y F.1)

#print axioms rawCharge_toMeasure_of_rankTail
#print axioms rankHeadStoneBody_compact
#print axioms rankHeadStoneBody_native_exact

noncomputable def physicalSetwiseRead (ν : Measure S) :
    ((B₀ : ConcreteSetAlgebra S).Event → ℝ) := fun U => ν.real U.1

noncomputable def physicalRadonWeak (ν : FiniteMeasure Z₀) :
    WeakSpace ℝ (C(Z₀,ℝ) →L[ℝ] ℝ) := by
  let : IsFiniteMeasure ν.val := ν.2
  exact Phi26.radonBanachWeak ν.val

noncomputable def physicalWeakRead (ν : Measure S) [IsFiniteMeasure ν] :
    WeakSpace ℝ (C(Z₀,ℝ) →L[ℝ] ℝ) :=
  physicalRadonWeak (physicalStoneRadon ν).1

noncomputable def weakStoneReadout (f : WeakSpace ℝ (C(Z₀,ℝ) →L[ℝ] ℝ)) :
    ((B₀ : ConcreteSetAlgebra S).Event → ℝ) :=
  fun U => (toWeakSpace ℝ (C(Z₀,ℝ) →L[ℝ] ℝ)).symm f (rawStoneHatIndicator B₀ U)

theorem weakStoneReadout_continuous :
    Continuous (weakStoneReadout (S := S)) := by
  apply continuous_pi
  intro U
  exact WeakBilin.eval_continuous (topDualPairing ℝ _).flip
    (ContinuousLinearMap.apply ℝ ℝ (rawStoneHatIndicator B₀ U))

theorem weakStoneReadout_physical (ν : Measure S) [IsFiniteMeasure ν] :
    weakStoneReadout (physicalWeakRead ν) = physicalSetwiseRead ν := by
  funext U
  change (∫ x, rawStoneHatIndicator B₀ U x ∂(physicalStoneRadon ν).1.val) = ν.real U.1
  rw [rawStone_integral_hatIndicator]
  unfold Measure.real
  exact congrArg ENNReal.toReal (observationRadon_hat B₀ (fun _ h => h) ν U)

theorem rankHeadStoneBody_weak_continuous
    {p : S → X} (hp : Measurable p) (μ : Measure X)
    {R : ℕ → Set X} (hR : ∀ n, MeasurableSet (R n))
    (τ : ℕ → Measure S) [∀ n, IsFiniteMeasure (τ n)]
    (htail : Tendsto (fun n => μ (R (n+1))) atTop (𝓝 0)) :
    Continuous (fun ξ : rankHeadStoneBody hp μ R hR τ => physicalRadonWeak ξ.1.1) := by
  let Q := rankHeadStoneBody hp μ R hR τ
  let ν (ξ : Q) : FiniteMeasure Z₀ := ξ.1.1
  change Continuous (fun ξ : Q => physicalRadonWeak (ν ξ))
  apply Phi27.weakContinuous_of_controlled_clopenTruncations ν
    (continuous_subtype_val.comp continuous_subtype_val)
  intro ε he
  let e := ENNReal.ofReal ε
  have he' : 0 < e := ENNReal.ofReal_pos.mpr he
  obtain ⟨N,hN⟩ := ((tendsto_order.mp htail).2 e he').exists
  let U : (B₀ : ConcreteSetAlgebra S).Event := ⟨p ⁻¹' R (N+1),hp (hR (N+1))⟩
  let V : (B₀ : ConcreteSetAlgebra S).Event := ⟨U.1ᶜ,(B₀ : ConcreteSetAlgebra S).compl_mem U.2⟩
  let K := rawStoneHat B₀ V
  let ρ := physicalStoneRadon (τ N)
  let η : Measure Z₀ := ρ.1.val
  refine ⟨K,η,ρ.1.2,rawStoneHat_isClopen B₀ V,ρ.2,fun ξ => ⟨?_,?_⟩⟩
  · let σ : Measure Z₀ := (ν ξ).val
    let : IsFiniteMeasure σ := (ν ξ).2
    let : σ.Regular := ξ.1.2
    let : IsFiniteMeasure η := ρ.1.2
    let : η.Regular := ρ.2
    let : (σ.restrict K).Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top σ K)
    apply finiteRegular_le_of_clopen_basis (σ.restrict K) η (rawStoneHat_basis_all_clopens B₀)
    intro H hH
    obtain ⟨D,hD⟩ := rawStoneHat_surj_clopen B₀ hH
    rw [← hD,Measure.restrict_apply ((rawStoneHat_isClopen B₀ D).isClosed.measurableSet)]
    have he := rawStoneHat_event_inter B₀ D V
    change σ (rawStoneHat B₀ D ∩ rawStoneHat B₀ V) ≤ ρ.1.val (rawStoneHat B₀ D)
    rw [← he]
    have hρ : ρ.1.val (rawStoneHat B₀ D) = τ N D.1 :=
      observationRadon_hat B₀ (fun _ h => h) (τ N) D
    exact (ξ.2.2 N D).trans_eq hρ.symm
  · have hKU : Kᶜ = rawStoneHat B₀ U := by
      change (rawStoneHat B₀ ⟨U.1ᶜ,(B₀ : ConcreteSetAlgebra S).compl_mem U.2⟩)ᶜ = _
      rw [rawStoneHat_compl,compl_compl]
    rw [hKU,measureReal_def]
    have hEq : (ν ξ).val (rawStoneHat B₀ U) = μ (R (N+1)) := ξ.2.1 _ (hR _)
    exact (congrArg ENNReal.toReal hEq).le.trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hN.le).trans_eq (ENNReal.toReal_ofReal he.le))

theorem finiteRank_physicalWeak_setwise
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ → Set X} (hR : ∀ n, MeasurableSet (R n))
    (τ : ∀ n : ℕ, RankHeadControl P p μ R n)
    (htail : Tendsto (fun n => μ (R (n+1))) atTop (𝓝 0)) :
    IsCompact (range (fun y => physicalWeakRead (P y))) ∧
      IsCompact (range (fun y => physicalSetwiseRead (P y))) ∧
      TopologicalSpace.induced (fun y => physicalWeakRead (P y)) inferInstance =
        TopologicalSpace.induced (fun y => physicalSetwiseRead (P y)) inferInstance := by
  classical
  let Q := rankHeadStoneBody hp μ R hR (fun n => (τ n).controller)
  have hQEq : Q = range (fun y => physicalStoneRadon (P y)) :=
    rankHeadStoneBody_native_exact P hp μ hP hFull hR τ htail
  let (n : ℕ) : IsFiniteMeasure (τ n).controller := (τ n).finite
  have hQ : IsCompact Q := rankHeadStoneBody_compact hp μ R hR (fun n => (τ n).controller)
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let pR (y : Y) : Q := ⟨physicalStoneRadon (P y),hQEq.symm ▸ mem_range_self y⟩
  have hpR : Function.Surjective pR := by
    intro ξ
    have h : ξ.1 ∈ range (fun y => physicalStoneRadon (P y)) :=
      (congrArg (fun B => ξ.1 ∈ B) hQEq).mp ξ.2
    obtain ⟨y,hy⟩ := h
    exact ⟨y,Subtype.ext hy⟩
  let lw (ξ : Q) := physicalRadonWeak ξ.1.1
  let ls (ξ : Q) := fun U : (B₀ : ConcreteSetAlgebra S).Event =>
    ξ.1.1.val.real (rawStoneHat B₀ U)
  have hlw : Continuous lw := rankHeadStoneBody_weak_continuous hp μ hR (fun n => (τ n).controller) htail
  have hls : Continuous ls := continuous_pi (fun U =>
    (rawStone_continuous_hatValue U).comp continuous_subtype_val)
  have hlwP : lw ∘ pR = fun y => physicalWeakRead (P y) := rfl
  have hlsP : ls ∘ pR = fun y => physicalSetwiseRead (P y) := by
    funext y U
    exact congrArg ENNReal.toReal (observationRadon_hat B₀ (fun _ h => h) (P y) U)
  have hlinj : Function.Injective ls := by
    intro ξ η h
    apply Subtype.ext
    have hd : radonRawCharge ξ.1 = radonRawCharge η.1 := by
      let : IsFiniteMeasure ξ.1.1.val := ξ.1.1.2
      let : IsFiniteMeasure η.1.1.val := η.1.1.2
      apply FinitePositiveEventCharge.ext_value
      intro U
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ξ.1.1.val _)
        (measure_ne_top η.1.1.val _)).mp (congrFun h U)
    rw [← rawChargeRadon_of_radonRawCharge ξ.1,← rawChargeRadon_of_radonRawCharge η.1,hd]
  have hind : IsInducing ls := (hls.isClosedEmbedding hlinj).toIsEmbedding.toIsInducing
  refine ⟨?_,?_,le_antisymm ?_ ?_⟩
  · rw [← hlwP,hpR.range_comp]
    exact isCompact_range hlw
  · rw [← hlsP,hpR.range_comp]
    exact isCompact_range hls
  · let : TopologicalSpace Y := TopologicalSpace.induced (fun y => physicalWeakRead (P y)) inferInstance
    have he : weakStoneReadout ∘ (fun y => physicalWeakRead (P y)) = (fun y => physicalSetwiseRead (P y)) :=
      funext (fun y => weakStoneReadout_physical (P y))
    apply continuous_iff_le_induced.mp
    rw [← he]
    exact weakStoneReadout_continuous.comp continuous_induced_dom
  · let : TopologicalSpace Y := TopologicalSpace.induced (fun y => physicalSetwiseRead (P y)) inferInstance
    have hc : Continuous pR := hind.continuous_iff.mpr (by rw [hlsP]; exact continuous_induced_dom)
    apply continuous_iff_le_induced.mp
    rw [← hlwP]
    exact hlw.comp hc

#print axioms finiteRank_physicalWeak_setwise

theorem physicalSetwiseCompact_of_weakCompact
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)]
    (h : IsCompact (range (fun y => physicalWeakRead (P y)))) :
    IsCompact (range (fun y => physicalSetwiseRead (P y))) := by
  have hc := h.image weakStoneReadout_continuous
  have he : weakStoneReadout '' range (fun y => physicalWeakRead (P y)) =
      range (fun y => physicalSetwiseRead (P y)) := by
    ext u
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y,(weakStoneReadout_physical (P y)).symm⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,mem_range_self y,weakStoneReadout_physical (P y)⟩
  rwa [← he]

theorem disjointCapacity_obstruction_to_setwiseCompact
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)]
    (C : ℕ → Set S) (hC : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (Function.onFun Disjoint C)) {r : ℝ≥0∞}
    (hr : 0 < r) (hrf : r ≠ ∞)
    (hbig : ∀ j, ∃ y, r < P y (C j)) :
    ¬ IsCompact (range (fun y => physicalSetwiseRead (P y))) := by
  classical
  intro hcompact
  choose y hy using hbig
  let B (n : ℕ) := ⋃ j : {j : ℕ // n ≤ j}, C j.1
  have hB (n) : MeasurableSet (B n) := MeasurableSet.iUnion (fun j => hC j.1)
  have hAnti : Antitone B := by
    intro i j hij x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨k.1,hij.trans k.2⟩,hk⟩
  have h0 : (⋂ n, B n) = ∅ := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp (mem_iInter.mp hx 0)
      obtain ⟨k,hk⟩ := mem_iUnion.mp (mem_iInter.mp hx (j.1+1))
      exact disjoint_left.mp (hd (ne_of_lt k.2)) hj hk
    · exact False.elim
  have hlarge (n j : ℕ) (hnj : n ≤ j) : r < P (y j) (B n) :=
    (hy j).trans_le (measure_mono (fun _ hx => mem_iUnion.mpr ⟨⟨j,hnj⟩,hx⟩))
  let f (n : ℕ) := physicalSetwiseRead (P (y n))
  obtain ⟨u,hu,hf⟩ := hcompact.exists_mapClusterPt_of_frequently (l := (atTop : Filter ℕ))
    (Eventually.of_forall (fun n => mem_range_self (y n))).frequently
  obtain ⟨z,rfl⟩ := hu
  have hb (n : ℕ) : r.toReal ≤ (P z).real (B n) := by
    by_contra! hn
    let E : (B₀ : ConcreteSetAlgebra S).Event := ⟨B n,hB n⟩
    have hν : ∀ᶠ v in 𝓝 (physicalSetwiseRead (P z)), v E < r.toReal :=
      (continuous_apply E).continuousAt (Iio_mem_nhds hn)
    have hfq := hf.frequently hν
    obtain ⟨j,hj,hjn⟩ := (hfq.and_eventually (eventually_ge_atTop n)).exists
    exact (not_lt_of_ge hj.le)
      ((ENNReal.toReal_lt_toReal hrf (measure_ne_top _ _)).mpr (hlarge n j hjn))
  have ht := tendsto_measure_iInter_atTop (μ := P z) (fun n => (hB n).nullMeasurableSet)
    hAnti ⟨0,measure_ne_top _ _⟩
  rw [h0,measure_empty] at ht
  have hrt : Tendsto (fun n => (P z).real (B n)) atTop (𝓝 (0 : ℝ)) := by
    have he := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    rw [ENNReal.toReal_zero] at he
    change Tendsto (ENNReal.toReal ∘ ((P z) ∘ B)) atTop (𝓝 0)
    exact he
  have hz : r.toReal ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hrt (Eventually.of_forall hb)
  exact (not_le_of_gt (ENNReal.toReal_pos hr.ne' hrf)) hz

/-- The complete numbered Disjoint observations theorem, in the same
full-event Stone Banach-weak model as the sigma-join theorem. -/
theorem disjointObservations (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (A : ConcreteSetAlgebra S) (hA : ∀ C ∈ A.events, MeasurableSet C)
    (hGen : ‹MeasurableSpace S› = MeasurableSpace.generateFrom (observationGenerators p A.events) ∨
      (∀ y C, MeasurableSet C → ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ Q, MeasurableSet[MeasurableSpace.generateFrom (observationGenerators p A.events)] Q ∧
          P y (Q ∆ C) < ε)) :
    ∃ R : ℕ → Set X, Antitone R ∧
      (∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
      (∀ n, ObservationRankLevel P p μ A.events n (R n)) ∧
      (⨆ C : DisjointObservationSequence A, liminf (fun j => observationCapacity P (C.1 j).1) atTop) =
        μ (⋂ n, R n) ∧
      (⨆ C : DisjointObservationSequence A, limsup (fun j => observationCapacity P (C.1 j).1) atTop) =
        μ (⋂ n, R n) ∧
      (IsCompact (range (fun y => physicalWeakRead (P y))) ↔ μ (⋂ n, R n) = 0) ∧
      (IsCompact (range (fun y => physicalSetwiseRead (P y))) ↔ μ (⋂ n, R n) = 0) ∧
      (μ (⋂ n, R n) = 0 →
        TopologicalSpace.induced (fun y => physicalWeakRead (P y)) inferInstance =
          TopologicalSpace.induced (fun y => physicalSetwiseRead (P y)) inferInstance) := by
  obtain ⟨R,hAnti,hR,⟨z⟩,hAR,hlo,hhi⟩ := disjointObservations_capacity_exact P hp μ hP hFull A hA hGen
  classical
  let τ (n : ℕ) := Classical.choice (finiteSimplex_headControl P hp μ hP hAnti hR z n)
  let T (n : ℕ) := R (n+1)
  have ht (n) : MeasurableSet (T n) := (hR (n+1)).1
  have htA : Antitone T := fun i j h => hAnti (Nat.succ_le_succ h)
  have hU : (⋂ n, T n) = ⋂ n, R n := by
    ext x
    constructor
    · intro h
      exact mem_iInter.mpr (fun n => hAnti (Nat.le_succ n) (mem_iInter.mp h n))
    · exact fun h => mem_iInter.mpr (fun n => mem_iInter.mp h (n+1))
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (fun n => (ht n).nullMeasurableSet)
    htA ⟨0,measure_ne_top _ _⟩
  rw [hU] at hlim
  have hz := fun h0 : μ (⋂ n, R n) = 0 =>
    finiteRank_physicalWeak_setwise P hp μ hP hFull (fun n => (hR n).1) τ (h0 ▸ hlim)
  have hnei : (IsCompact (range (fun y => physicalSetwiseRead (P y)))) →
      μ (⋂ n, R n) = 0 := by
    intro hc
    by_contra hn
    obtain ⟨r,hpr,hr⟩ := exists_between (bot_lt_iff_ne_bot.mpr hn)
    obtain ⟨C,hCb⟩ := disjointObservations_sequence_above P hp μ hP hFull A hA hAR hr
    exact disjointCapacity_obstruction_to_setwiseCompact P (fun i => (C.1 i).1)
      (fun i => hA _ (C.1 i).2) C.2 hpr (ne_top_of_le_ne_top (measure_ne_top _ _) hr.le)
      (fun i => lt_iSup_iff.mp (hCb i)) hc
  exact ⟨R,hAnti,hR,hAR,hlo,hhi,⟨fun hc => hnei (physicalSetwiseCompact_of_weakCompact P hc),
    fun h => (hz h).1⟩,⟨hnei,fun h => (hz h).2.1⟩,fun h => (hz h).2.2⟩

#print axioms disjointCapacity_obstruction_to_setwiseCompact
#print axioms disjointObservations

end PhysicalCompactnessOfRankHeads

end InvariantsAndUniversality.MeasureGeometry
