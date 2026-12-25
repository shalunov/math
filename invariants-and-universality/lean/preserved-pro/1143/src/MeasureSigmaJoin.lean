module

public import MeasureGeometry
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Order
import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section
open TopologicalSpace
open scoped NNReal

open MeasureTheory Set Function Filter Topology
open scoped ENNReal
namespace InvariantsAndUniversality.MeasureGeometry
set_option maxHeartbeats 450000

section ActualFiniteRefinement
variable {Ω : Type*} {n : MeasurableSpace Ω}

/-- Take every product cell in the common refinement, including empty
ones, without adding base cuts to the output algebra. -/
noncomputable def RawOutputFinitePartition.common (P Q : RawOutputFinitePartition n) :
    RawOutputFinitePartition n := by
  classical
  let e := Fintype.equivFin (Fin P.width × Fin Q.width)
  refine ⟨Fintype.card (Fin P.width × Fin Q.width),
    (fun a => P.cell (e.symm a).1 ∩ Q.cell (e.symm a).2), ?_, ?_, ?_⟩
  · intro a
    exact (P.event (e.symm a).1).inter (Q.event (e.symm a).2)
  · intro a b hab
    by_cases h : (e.symm a).1 = (e.symm b).1
    · have he : (e.symm a).2 ≠ (e.symm b).2 := fun h' => hab (e.symm.injective (Prod.ext h h'))
      exact (Q.disjoint he).mono inter_subset_right inter_subset_right
    · exact (P.disjoint h).mono inter_subset_left inter_subset_left
  · ext x
    refine ⟨fun _ => Set.mem_univ _,fun _ => ?_⟩
    have hp : x ∈ ⋃ i, P.cell i := by rw [P.cover]; exact Set.mem_univ _
    have hq : x ∈ ⋃ j, Q.cell j := by rw [Q.cover]; exact Set.mem_univ _
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hq
    exact Set.mem_iUnion.mpr ⟨e (i,j),by simpa only [Equiv.symm_apply_apply] using
      (show x ∈ P.cell i ∩ Q.cell j from ⟨hi,hj⟩)⟩

def rawOutputTrivialPartition (n : MeasurableSpace Ω) : RawOutputFinitePartition n where
  width := 1
  cell := fun _ => univ
  event := fun _ => @MeasurableSet.univ Ω n
  disjoint := fun _ _ h => False.elim (h (Subsingleton.elim _ _))
  cover := by
    ext x
    exact ⟨fun _ => Set.mem_univ _,fun hx => Set.mem_iUnion.mpr ⟨0,hx⟩⟩

noncomputable def rawOutputBinaryPartition (U : Set Ω) (hU : RawMS n U) :
    RawOutputFinitePartition n := by
  classical
  refine ⟨2,(fun i => if i = 0 then U else Uᶜ), ?_, ?_, ?_⟩
  · intro i
    split
    · exact hU
    · exact hU.compl
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    · exact Set.disjoint_left.mpr (fun _ hx hy => hy hx)
    · exact Set.disjoint_left.mpr (fun _ hx hy => hx hy)
  · ext x
    constructor
    · exact fun _ => Set.mem_univ _
    · intro _
      by_cases h : x ∈ U
      · exact Set.mem_iUnion.mpr ⟨0,by simpa using h⟩
      · exact Set.mem_iUnion.mpr ⟨1,by simpa using h⟩

variable {m : MeasurableSpace Ω} (μ : @Measure Ω m)

theorem rawFiniteHullCount_common_eq (P Q : RawOutputFinitePartition n) (x : Ω) :
    rawFiniteHullCount (m := m) μ (P.common Q) x =
      ∑ i, ∑ j, rawHullBit (m := m) μ (P.cell i ∩ Q.cell j) x := by
  classical
  rw [rawFiniteHullCount_sum_bits]
  let e := Fintype.equivFin (Fin P.width × Fin Q.width)
  let f : Fin P.width × Fin Q.width → ℕ :=
    fun a => rawHullBit (m := m) μ (P.cell a.1 ∩ Q.cell a.2) x
  change (∑ i, f (e.symm i)) = _
  rw [Equiv.sum_comp e.symm f, Fintype.sum_prod_type]

theorem rawFiniteHullCount_binary_split (P : RawOutputFinitePartition n) (U : Set Ω)
    (hU : RawMS n U) (x : Ω) :
    rawFiniteHullCount (m := m) μ (P.common (rawOutputBinaryPartition U hU)) x =
      ∑ i, (rawHullBit (m := m) μ (P.cell i ∩ U) x +
        rawHullBit (m := m) μ (P.cell i ∩ Uᶜ) x) := by
  classical
  rw [rawFiniteHullCount_common_eq]
  congr 1

variable [@IsFiniteMeasure Ω m μ]

theorem rawFiniteHullCount_common_left (P Q : RawOutputFinitePartition n) :
    ∀ᵐ x ∂μ, rawFiniteHullCount (m := m) μ P x ≤ rawFiniteHullCount (m := m) μ (P.common Q) x := by
  classical
  have hHat (i : Fin P.width) : rawBaseHull (m := m) μ (P.cell i) =ᵐ[μ]
      ⋃ j : Fin Q.width, rawBaseHull (m := m) μ (P.cell i ∩ Q.cell j) := by
    have he : (⋃ j : Fin Q.width, P.cell i ∩ Q.cell j) = P.cell i := by
      rw [← inter_iUnion,Q.cover,inter_univ]
    have hz := rawBaseHull_iUnion_ae (m := m) μ (fun j : Fin Q.width => P.cell i ∩ Q.cell j)
    rw [he] at hz
    exact hz
  have hall : ∀ᵐ x ∂μ, ∀ i : Fin P.width,
      (x ∈ rawBaseHull (m := m) μ (P.cell i)) =
        (x ∈ ⋃ j : Fin Q.width, rawBaseHull (m := m) μ (P.cell i ∩ Q.cell j)) :=
    ae_all_iff.mpr hHat
  filter_upwards [hall] with x hx
  rw [rawFiniteHullCount_sum_bits μ P,rawFiniteHullCount_common_eq]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : x ∈ rawBaseHull (m := m) μ (P.cell i)
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ((Iff.of_eq (hx i)).mp hi)
    have he : rawHullBit (m := m) μ (P.cell i) x =
        rawHullBit (m := m) μ (P.cell i ∩ Q.cell j) x := by simp [rawHullBit,hi,hj]
    rw [he]
    exact Finset.single_le_sum (f := fun k : Fin Q.width =>
      rawHullBit (m := m) μ (P.cell i ∩ Q.cell k) x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  · simp [rawHullBit,hi]

omit [IsFiniteMeasure μ] in
theorem rawFiniteHullCount_common_comm (P Q : RawOutputFinitePartition n) (x : Ω) :
    rawFiniteHullCount (m := m) μ (P.common Q) x = rawFiniteHullCount (m := m) μ (Q.common P) x := by
  classical
  rw [rawFiniteHullCount_common_eq,rawFiniteHullCount_common_eq,Finset.sum_comm]
  congr 1
  funext j
  congr 1
  funext i
  rw [inter_comm]

theorem rawFiniteHullCount_common_right (P Q : RawOutputFinitePartition n) :
    ∀ᵐ x ∂μ, rawFiniteHullCount (m := m) μ Q x ≤ rawFiniteHullCount (m := m) μ (P.common Q) x := by
  filter_upwards [rawFiniteHullCount_common_left μ Q P] with x hx
  rw [rawFiniteHullCount_common_comm]
  exact hx

#print axioms rawFiniteHullCount_common_left
#print axioms rawFiniteHullCount_common_right
#print axioms rawFiniteHullCount_binary_split
end ActualFiniteRefinement

section FirstFiniteAttainment
variable {Ω : Type*} {m n : MeasurableSpace Ω}
variable (μ : @Measure Ω m)

theorem rawFiniteHullCount_compare_measurable (P Q : RawOutputFinitePartition n) :
    RawMS m {x | rawFiniteHullCount (m := m) μ P x ≤ rawFiniteHullCount (m := m) μ Q x} := by
  let A (k : ℕ) := {x | k + 1 ≤ rawFiniteHullCount (m := m) μ P x}
  let B (k : ℕ) := {x | k ≤ rawFiniteHullCount (m := m) μ Q x}
  have he : {x | rawFiniteHullCount (m := m) μ P x ≤ rawFiniteHullCount (m := m) μ Q x} =
      ⋃ k, (A k)ᶜ ∩ B k := by
    ext x
    constructor
    · intro h
      let a := rawFiniteHullCount (m := m) μ P x
      exact Set.mem_iUnion.mpr ⟨a,show ¬ a + 1 ≤ a ∧ a ≤ rawFiniteHullCount (m := m) μ Q x from
        ⟨by omega,h⟩⟩
    · intro h
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h
      have hs : ¬ k+1 ≤ rawFiniteHullCount (m := m) μ P x := hk.1
      have ht : k ≤ rawFiniteHullCount (m := m) μ Q x := hk.2
      change rawFiniteHullCount (m := m) μ P x ≤ rawFiniteHullCount (m := m) μ Q x
      omega
  rw [he]
  exact @MeasurableSet.iUnion Ω ℕ m _ _ (fun k =>
    (measurable_rawFiniteHullCount_level (m := m) μ P (k+1)).compl.inter
      (measurable_rawFiniteHullCount_level (m := m) μ Q k))

/-- The set where the i-th finite partition attains the supremum of the
countable test list. These events are actual base events. -/
def rawFiniteRankAttained (P : ℕ → RawOutputFinitePartition n) (i : ℕ) : Set Ω :=
  {x | ∀ j : ℕ, rawFiniteHullCount (m := m) μ (P j) x ≤ rawFiniteHullCount (m := m) μ (P i) x}

theorem rawFiniteRankAttained_measurable (P : ℕ → RawOutputFinitePartition n) (i : ℕ) :
    RawMS m (rawFiniteRankAttained (m := m) μ P i) := by
  have h : rawFiniteRankAttained (m := m) μ P i =
      ⋂ j : ℕ, {x | rawFiniteHullCount (m := m) μ (P j) x ≤ rawFiniteHullCount (m := m) μ (P i) x} :=
    Set.ext (fun x => by simp only [rawFiniteRankAttained,Set.mem_ofPred_eq,Set.mem_iInter])
  rw [h]
  exact @MeasurableSet.iInter Ω ℕ m _ _ (fun j => rawFiniteHullCount_compare_measurable (m := m) μ (P j) (P i))

/-- Lexicographically first attainment, not a choice of pointwise
versions for uncountably many partitions. -/
def rawFiniteRankFirst (P : ℕ → RawOutputFinitePartition n) (i : ℕ) : Set Ω :=
  rawFiniteRankAttained (m := m) μ P i \ ⋃ j : ℕ, ⋃ _ : j < i, rawFiniteRankAttained (m := m) μ P j

theorem rawFiniteRankFirst_measurable (P : ℕ → RawOutputFinitePartition n) (i : ℕ) :
    RawMS m (rawFiniteRankFirst (m := m) μ P i) :=
  (rawFiniteRankAttained_measurable (m := m) μ P i).diff
    (@MeasurableSet.iUnion Ω ℕ m _ _ fun j =>
      @MeasurableSet.iUnion Ω (j < i) m _ _ fun _ => rawFiniteRankAttained_measurable (m := m) μ P j)

theorem rawFiniteRankFirst_disjoint (P : ℕ → RawOutputFinitePartition n) :
    Pairwise fun i j => Disjoint (rawFiniteRankFirst (m := m) μ P i) (rawFiniteRankFirst (m := m) μ P j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj.2 (Set.mem_iUnion₂.mpr ⟨i,h,hi.1⟩)
  · exact hi.2 (Set.mem_iUnion₂.mpr ⟨j,h,hj.1⟩)

theorem rawFiniteRankFirst_union (P : ℕ → RawOutputFinitePartition n) :
    (⋃ i, rawFiniteRankFirst (m := m) μ P i) = ⋃ i, rawFiniteRankAttained (m := m) μ P i := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i,hi.1⟩
  · intro hx
    have he : ∃ i, x ∈ rawFiniteRankAttained (m := m) μ P i := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨Nat.find he,Nat.find_spec he,?_⟩
    intro h
    obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp h
    exact Nat.find_min he hj hxj

variable [@IsFiniteMeasure Ω m μ]

/-- Countable refinement test. The condition is quantified only over
countable physical lists (not simultaneously over all raw tests). -/
def RawHullCountBoundedAE (n : MeasurableSpace Ω) : Prop :=
  ∀ P : ℕ → RawOutputFinitePartition n, ∀ᵐ x ∂μ,
    BddAbove (Set.range fun i => rawFiniteHullCount (m := m) μ (P i) x)

/-- An enumeration can be taken cumulative. First use countably many
witnesses for the integer levels, then take finite common refinements
inside the actual output sigma algebra. -/
theorem rawFiniteHullCount_cofinal_refining :
    ∃ P : ℕ → RawOutputFinitePartition n,
      (∀ i j, ∃ k, (P (i+1)).cell j ⊆ (P i).cell k) ∧
      (∀ i, ∀ᵐ x ∂μ, rawFiniteHullCount (m := m) μ (P i) x ≤
        rawFiniteHullCount (m := m) μ (P (i+1)) x) ∧
      (∀ Q : RawOutputFinitePartition n, ∀ᵐ x ∂μ, ∃ i : ℕ,
        rawFiniteHullCount (m := m) μ Q x ≤ rawFiniteHullCount (m := m) μ (P i) x) := by
  classical
  obtain ⟨J,hJ,hco⟩ := rawFiniteHullCount_countable_support (m := m) (n := n) μ
  let P₀ := rawOutputTrivialPartition n
  let S := insert P₀ J
  have hS : S.Countable := hJ.insert _
  obtain ⟨E,hE⟩ := hS.exists_eq_range ⟨P₀,Set.mem_insert _ _⟩
  let P : ℕ → RawOutputFinitePartition n := Nat.rec (E 0) (fun i Q => Q.common (E (i+1)))
  have hE' (i : ℕ) : ∀ᵐ x ∂μ, rawFiniteHullCount (m := m) μ (E i) x ≤
      rawFiniteHullCount (m := m) μ (P i) x := by
    cases i with
    | zero => exact Filter.Eventually.of_forall (fun _ => le_rfl)
    | succ i => exact rawFiniteHullCount_common_right (m := m) μ (P i) (E (i+1))
  have hAll : ∀ᵐ x ∂μ, ∀ i, rawFiniteHullCount (m := m) μ (E i) x ≤
      rawFiniteHullCount (m := m) μ (P i) x := ae_all_iff.mpr hE'
  refine ⟨P,fun i j => ?_,fun i => rawFiniteHullCount_common_left (m := m) μ (P i) (E (i+1)),fun Q => ?_⟩
  · let e := Fintype.equivFin (Fin (P i).width × Fin (E (i+1)).width)
    exact ⟨(e.symm j).1,inter_subset_left⟩
  · filter_upwards [hco Q,hAll] with x hx he
    obtain ⟨Q',hq⟩ := hx (rawFiniteHullCount (m := m) μ Q x) le_rfl
    have hm : Q'.1 ∈ Set.range E := hE ▸ (Set.mem_insert_of_mem _ Q'.2 : Q'.1 ∈ S)
    obtain ⟨i,hi⟩ := hm
    exact ⟨i,hq.trans (hi ▸ he i)⟩

/-- The null exceptional patch is a genuine raw base piece with the
trivial one-cell output partition. Every other patch uses the first
list element that attains the finite rank. -/
theorem rawFiniteRank_stoppedBlocks_of_bounded
    (hFinite : RawHullCountBoundedAE (m := m) μ n) :
    ∃ b : RawFiniteBlocks m n,
      ∀ (i : b.Index) (U : Set Ω), RawMS n U →
        μ (rawBaseHull (m := m) μ (b.cell i ∩ U) ∩ rawBaseHull (m := m) μ (b.cell i ∩ Uᶜ)) = 0 := by
  classical
  obtain ⟨P,_,_,hCo⟩ := rawFiniteHullCount_cofinal_refining (m := m) (n := n) μ
  let F := rawFiniteRankFirst (m := m) μ P
  let Z := (⋃ i, F i)ᶜ
  have hm (i : ℕ) : RawMS m (F i) := rawFiniteRankFirst_measurable (m := m) μ P i
  have hZ : RawMS m Z := (@MeasurableSet.iUnion Ω ℕ m _ _ hm).compl
  have hFull : ∀ᵐ x ∂μ, x ∈ ⋃ i, F i := by
    filter_upwards [hFinite P] with x hx
    let E := Set.range (fun i => rawFiniteHullCount (m := m) μ (P i) x)
    have hNE : E.Nonempty := ⟨_,Set.mem_range_self 0⟩
    obtain ⟨i,hi⟩ := Nat.sSup_mem hNE hx
    rw [rawFiniteRankFirst_union]
    refine Set.mem_iUnion.mpr ⟨i,fun j => ?_⟩
    exact (le_csSup hx (Set.mem_range_self j)).trans_eq hi.symm
  have hz : μ Z = 0 := ae_iff.mp hFull
  let base : ℕ → Set Ω := fun i => Nat.casesOn i Z F
  let test : ℕ → RawOutputFinitePartition n := fun i => Nat.casesOn i (rawOutputTrivialPartition n) P
  have hb (i : ℕ) : RawMS m (base i) := by cases i; exact hZ; exact hm _
  have hbd : Pairwise fun i j => Disjoint (base i) (base j) := by
    intro i j h
    cases i <;> cases j
    · exact False.elim (h rfl)
    · exact Set.disjoint_left.mpr (fun x hx hy => hx (Set.mem_iUnion.mpr ⟨_,hy⟩))
    · exact Set.disjoint_left.mpr (fun x hx hy => hy (Set.mem_iUnion.mpr ⟨_,hx⟩))
    · exact rawFiniteRankFirst_disjoint (m := m) μ P (fun he => h (congrArg Nat.succ he))
  have hbc : (⋃ i, base i) = univ := by
    ext x
    refine ⟨fun _ => Set.mem_univ _,fun _ => ?_⟩
    by_cases h : x ∈ ⋃ i, F i
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact Set.mem_iUnion.mpr ⟨i+1,hi⟩
    · exact Set.mem_iUnion.mpr ⟨0,h⟩
  let b : RawFiniteBlocks m n :=
    ⟨base,hb,hbd,hbc,fun i => (test i).width,fun i => (test i).cell,
      fun i => (test i).event,fun i => (test i).disjoint,fun i => (test i).cover⟩
  refine ⟨b,?_⟩
  rintro ⟨i,j⟩ U hU
  cases i with
  | zero =>
    exact measure_mono_null (μ := μ) inter_subset_left
      ((@measure_toMeasurable Ω m μ _).trans (measure_mono_null (μ := μ) (fun x hx => hx.1.1) hz))
  | succ i =>
    change μ (rawBaseHull (m := m) μ ((F i ∩ (P i).cell j) ∩ U) ∩
      rawBaseHull (m := m) μ ((F i ∩ (P i).cell j) ∩ Uᶜ)) = 0
    apply rawHull_stopped_split_of_no_count_increase (m := m) μ (P i).cell (F i) U (hm i) _ j
    filter_upwards [hCo ((P i).common (rawOutputBinaryPartition U hU))] with x hx hF
    obtain ⟨k,hk⟩ := hx
    rw [← rawFiniteHullCount_binary_split (m := m) μ (P i) U hU x,
      ← rawFiniteHullCount_sum_bits (m := m) μ (P i) x]
    exact hk.trans (hF.1 k)

/-- Finite hull rank implies the original raw σ-join conclusion, with
no Banach-weak assertion and no topological reinterpretation of Ω. -/
theorem rawSigmaJoin_of_finite_hull_rank (hFinite : RawHullCountBoundedAE (m := m) μ n) :
    ∃ b : RawFiniteBlocks m n,
      (∀ (i : b.Index) (U : Set Ω), RawMS (m ⊔ n) U →
        ∃ (M Z : Set Ω), RawMS m M ∧ RawMS m Z ∧ μ Z = 0 ∧
          ∀ x ∉ Z, (x ∈ b.cell i ∩ U ↔ x ∈ b.cell i ∩ M)) ∧
      (∀ d : FinitePositiveEventCharge (rawSigmaAlgebra (m ⊔ n)),
        (∀ Z (hZ : RawMS m Z), rawSigmaValue d Z ((le_sup_left : m ≤ m ⊔ n) _ hZ) = μ Z) →
        @RawChargeCountablyAdditive Ω (m ⊔ n) d) ∧
      MeasurableSpace.generateFrom (rawRelativeCompletedEvents (m := m) μ (m ⊔ n) ∪
        Set.range b.cell) = m ⊔ n := by
  obtain ⟨b,hStop⟩ := rawFiniteRank_stoppedBlocks_of_bounded (m := m) μ hFinite
  obtain ⟨htr,hGen⟩ := @rawFiniteBlocks_generation_of_stopped_splits Ω m n μ b hStop
  obtain ⟨hCA,_⟩ := @rawFiniteBlocks_converse_of_stopped_splits Ω m n μ inferInstance b hStop
  exact ⟨b,htr,hCA,hGen⟩

#print axioms rawFiniteRankFirst_union
#print axioms rawFiniteHullCount_cofinal_refining
#print axioms rawFiniteRank_stoppedBlocks_of_bounded
#print axioms rawSigmaJoin_of_finite_hull_rank
end FirstFiniteAttainment

end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Function Filter Topology
open scoped ENNReal
namespace InvariantsAndUniversality.MeasureGeometry
set_option maxHeartbeats 450000

section RelativeInfiniteRank
variable {Ω : Type*} {m n : MeasurableSpace Ω}
variable (μ : @Measure Ω m)

/-- A fixed finite output test read inside the actual remainder R. -/
noncomputable def rawRelativeHullCount (R : Set Ω) (P : RawOutputFinitePartition n) (x : Ω) : ℕ :=
  ∑ i, rawHullBit (m := m) μ (R ∩ P.cell i) x

theorem rawRelativeHullCount_univ (P : RawOutputFinitePartition n) (x : Ω) :
    rawRelativeHullCount (m := m) μ univ P x = rawFiniteHullCount (m := m) μ P x := by
  rw [rawRelativeHullCount,rawFiniteHullCount_sum_bits (m := m)]
  simp only [univ_inter]

noncomputable def rawRelativeHullActive (R : Set Ω) (P : RawOutputFinitePartition n) (x : Ω) :
    Finset (Fin P.width) := by
  classical
  exact Finset.univ.filter (fun i => x ∈ rawBaseHull (m := m) μ (R ∩ P.cell i))

theorem rawRelativeHullCount_filter (R : Set Ω) (P : RawOutputFinitePartition n) (x : Ω) :
    rawRelativeHullCount (m := m) μ R P x = (rawRelativeHullActive (m := m) μ R P x).card := by
  classical
  simp [rawRelativeHullCount,rawRelativeHullActive,rawHullBit]

theorem rawRelativeHullLevel_measurable (R : Set Ω) (P : RawOutputFinitePartition n) (k : ℕ) :
    RawMS m {x | k ≤ rawRelativeHullCount (m := m) μ R P x} := by
  classical
  let S := {s : Finset (Fin P.width) // s.card = k}
  have he : {x | k ≤ rawRelativeHullCount (m := m) μ R P x} =
      ⋃ s : S, ⋂ i ∈ s.1, rawBaseHull (m := m) μ (R ∩ P.cell i) := by
    ext x
    simp only [mem_ofPred_eq,rawRelativeHullCount_filter,rawRelativeHullActive]
    constructor
    · intro hx
      obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq hx
      exact Set.mem_iUnion.mpr ⟨⟨s,hc⟩,Set.mem_iInter₂.mpr
        (fun i hi => (Finset.mem_filter.mp (hs hi)).2)⟩
    · intro hx
      obtain ⟨⟨s,hc⟩,hs⟩ := Set.mem_iUnion.mp hx
      have hsub : s ⊆ Finset.univ.filter (fun i : Fin P.width =>
          x ∈ rawBaseHull (m := m) μ (R ∩ P.cell i)) :=
        fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,Set.mem_iInter₂.mp hs i hi⟩
      exact hc ▸ Finset.card_le_card hsub
  rw [he]
  exact @MeasurableSet.iUnion Ω S m _ _ (fun s =>
    @MeasurableSet.iInter Ω (Fin P.width) m _ _ (fun i =>
      @MeasurableSet.iInter Ω (i ∈ s.1) m _ _ (fun _ => @measurableSet_toMeasurable Ω m μ _)))

theorem rawRelativeHullCount_common_eq (R : Set Ω) (P Q : RawOutputFinitePartition n) (x : Ω) :
    rawRelativeHullCount (m := m) μ R (P.common Q) x =
      ∑ i, rawRelativeHullCount (m := m) μ (R ∩ P.cell i) Q x := by
  classical
  let e := Fintype.equivFin (Fin P.width × Fin Q.width)
  let f : Fin P.width × Fin Q.width → ℕ :=
    fun a => rawHullBit (m := m) μ (R ∩ (P.cell a.1 ∩ Q.cell a.2)) x
  change (∑ i, f (e.symm i)) = _
  rw [Equiv.sum_comp e.symm f, Fintype.sum_prod_type]
  simp only [f,rawRelativeHullCount,inter_assoc]

theorem rawRelativeHullCount_common_comm (R : Set Ω) (P Q : RawOutputFinitePartition n) (x : Ω) :
    rawRelativeHullCount (m := m) μ R (P.common Q) x =
      rawRelativeHullCount (m := m) μ R (Q.common P) x := by
  classical
  rw [rawRelativeHullCount_common_eq,rawRelativeHullCount_common_eq]
  simp only [rawRelativeHullCount,inter_assoc]
  rw [Finset.sum_comm]
  congr 1
  funext j
  congr 1
  funext i
  rw [inter_comm (P.cell i) (Q.cell j)]

variable [@IsFiniteMeasure Ω m μ]

theorem rawRelativeHullCount_common_left (R : Set Ω) (P Q : RawOutputFinitePartition n) :
    ∀ᵐ x ∂μ, rawRelativeHullCount (m := m) μ R P x ≤ rawRelativeHullCount (m := m) μ R (P.common Q) x := by
  classical
  have hHat (i : Fin P.width) : rawBaseHull (m := m) μ (R ∩ P.cell i) =ᵐ[μ]
      ⋃ j : Fin Q.width, rawBaseHull (m := m) μ ((R ∩ P.cell i) ∩ Q.cell j) := by
    have he : (⋃ j : Fin Q.width, (R ∩ P.cell i) ∩ Q.cell j) = R ∩ P.cell i := by
      rw [← inter_iUnion,Q.cover,inter_univ]
    have hz := rawBaseHull_iUnion_ae (m := m) μ (fun j : Fin Q.width => (R ∩ P.cell i) ∩ Q.cell j)
    rw [he] at hz
    exact hz
  have hall : ∀ᵐ x ∂μ, ∀ i : Fin P.width,
      (x ∈ rawBaseHull (m := m) μ (R ∩ P.cell i)) =
        (x ∈ ⋃ j : Fin Q.width, rawBaseHull (m := m) μ ((R ∩ P.cell i) ∩ Q.cell j)) :=
    ae_all_iff.mpr hHat
  filter_upwards [hall] with x hx
  rw [rawRelativeHullCount_common_eq]
  unfold rawRelativeHullCount
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : x ∈ rawBaseHull (m := m) μ (R ∩ P.cell i)
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ((Iff.of_eq (hx i)).mp hi)
    have he : rawHullBit (m := m) μ (R ∩ P.cell i) x =
        rawHullBit (m := m) μ ((R ∩ P.cell i) ∩ Q.cell j) x := by simp [rawHullBit,hi,hj]
    rw [he]
    exact Finset.single_le_sum (f := fun k : Fin Q.width =>
      rawHullBit (m := m) μ ((R ∩ P.cell i) ∩ Q.cell k) x)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  · simp [rawHullBit,hi]

theorem rawRelativeHullCount_common_right (R : Set Ω) (P Q : RawOutputFinitePartition n) :
    ∀ᵐ x ∂μ, rawRelativeHullCount (m := m) μ R Q x ≤ rawRelativeHullCount (m := m) μ R (P.common Q) x := by
  filter_upwards [rawRelativeHullCount_common_left (m := m) μ R Q P] with x hx
  rw [rawRelativeHullCount_common_comm]
  exact hx

theorem rawRelativeHullCount_mono {R S : Set Ω} (hRS : R ⊆ S) (P : RawOutputFinitePartition n) :
    ∀ᵐ x ∂μ, rawRelativeHullCount (m := m) μ R P x ≤ rawRelativeHullCount (m := m) μ S P x := by
  classical
  have hs : ∀ᵐ x ∂μ, ∀ i : Fin P.width, x ∈ rawBaseHull (m := m) μ (R ∩ P.cell i) →
      x ∈ rawBaseHull (m := m) μ (S ∩ P.cell i) :=
    ae_all_iff.mpr (fun i => rawBaseHull_mono_ae (m := m) μ (inter_subset_inter hRS Subset.rfl))
  filter_upwards [hs] with x hx
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : x ∈ rawBaseHull (m := m) μ (R ∩ P.cell i)
  · simp [rawHullBit,hi,hx i hi]
  · simp [rawHullBit,hi]

/-- The measurable infinite-rank patch relative to one fixed countable
physical list, read inside R. The ambient output class is unchanged. -/
def rawRelativeInfiniteRank (P : ℕ → RawOutputFinitePartition n) (R : Set Ω) : Set Ω :=
  ⋂ k : ℕ, ⋃ j : ℕ, {x | k ≤ rawRelativeHullCount (m := m) μ R (P j) x}

omit [IsFiniteMeasure μ] in
theorem rawRelativeInfiniteRank_measurable (P : ℕ → RawOutputFinitePartition n) (R : Set Ω) :
    RawMS m (rawRelativeInfiniteRank (m := m) μ P R) :=
  @MeasurableSet.iInter Ω ℕ m _ _ (fun k =>
    @MeasurableSet.iUnion Ω ℕ m _ _ (fun j => rawRelativeHullLevel_measurable (m := m) μ R (P j) k))

omit [IsFiniteMeasure μ] in
theorem rawRelativeInfiniteRank_spec (P : ℕ → RawOutputFinitePartition n) (R : Set Ω) (x : Ω) :
    x ∈ rawRelativeInfiniteRank (m := m) μ P R ↔
      ¬ BddAbove (Set.range fun j => rawRelativeHullCount (m := m) μ R (P j) x) := by
  classical
  constructor
  · rintro h ⟨k,hk⟩
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp h (k+1))
    have hle := hk (Set.mem_range_self j)
    change k+1 ≤ rawRelativeHullCount (m := m) μ R (P j) x at hj
    change rawRelativeHullCount (m := m) μ R (P j) x ≤ k at hle
    omega
  · intro h
    apply Set.mem_iInter.mpr
    intro k
    apply Set.mem_iUnion.mpr
    by_contra! hn
    apply h
    refine ⟨k,?_⟩
    rintro a ⟨j,rfl⟩
    have hlt := hn j
    change ¬ k ≤ rawRelativeHullCount (m := m) μ R (P j) x at hlt
    exact le_of_lt (not_le.mp hlt)

theorem rawRelativeInfiniteRank_mono_ae (P : ℕ → RawOutputFinitePartition n)
    {R S : Set Ω} (h : R ⊆ S) :
    rawRelativeInfiniteRank (m := m) μ P R ≤ᵐ[μ] rawRelativeInfiniteRank (m := m) μ P S := by
  have he : ∀ᵐ x ∂μ, ∀ j : ℕ, rawRelativeHullCount (m := m) μ R (P j) x ≤
      rawRelativeHullCount (m := m) μ S (P j) x :=
    ae_all_iff.mpr (fun j => rawRelativeHullCount_mono (m := m) μ h (P j))
  filter_upwards [he] with x hx
  change x ∈ rawRelativeInfiniteRank (m := m) μ P R →
    x ∈ rawRelativeInfiniteRank (m := m) μ P S
  intro hR
  apply Set.mem_iInter.mpr
  intro k
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hR k)
  exact Set.mem_iUnion.mpr ⟨j,hj.trans (hx j)⟩

/-- Under any single finite output partition, an infinite parent has
an infinite child. The other countably many tests stay the same. -/
theorem rawRelativeInfiniteRank_finite_cover (P : ℕ → RawOutputFinitePartition n)
    (Q : RawOutputFinitePartition n) (R : Set Ω) :
    rawRelativeInfiniteRank (m := m) μ P R ≤ᵐ[μ]
      ⋃ i : Fin Q.width, rawRelativeInfiniteRank (m := m) μ P (R ∩ Q.cell i) := by
  classical
  have he : ∀ᵐ x ∂μ, ∀ j : ℕ, rawRelativeHullCount (m := m) μ R (P j) x ≤
      ∑ i, rawRelativeHullCount (m := m) μ (R ∩ Q.cell i) (P j) x := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [rawRelativeHullCount_common_right (m := m) μ R Q (P j)] with x hx
    exact hx.trans_eq (rawRelativeHullCount_common_eq (m := m) μ R Q (P j) x)
  filter_upwards [he] with x hx
  change x ∈ rawRelativeInfiniteRank (m := m) μ P R → x ∈ ⋃ i : Fin Q.width,
    rawRelativeInfiniteRank (m := m) μ P (R ∩ Q.cell i)
  intro hR
  by_contra hn
  have hb (i : Fin Q.width) :
      BddAbove (Set.range fun j => rawRelativeHullCount (m := m) μ (R ∩ Q.cell i) (P j) x) := by
    apply Classical.byContradiction
    intro hi
    exact hn (Set.mem_iUnion.mpr ⟨i,(rawRelativeInfiniteRank_spec (m := m) μ P _ x).mpr hi⟩)
  choose b hb using hb
  apply (rawRelativeInfiniteRank_spec (m := m) μ P R x).mp hR
  refine ⟨∑ i, b i,?_⟩
  rintro z ⟨j,rfl⟩
  exact (hx j).trans (Finset.sum_le_sum (fun i _ => hb i (Set.mem_range_self j)))

/-- A cumulative physical output list, starting with the first test. -/
noncomputable def rawCumulativeOutputTests (P : ℕ → RawOutputFinitePartition n) :
    ℕ → RawOutputFinitePartition n := Nat.rec (P 0) (fun i Q => Q.common (P (i+1)))

theorem rawRelativeHullCount_cumulative_mono (P : ℕ → RawOutputFinitePartition n) (R : Set Ω) :
    ∀ᵐ x ∂μ, Monotone (fun i => rawRelativeHullCount (m := m) μ R (rawCumulativeOutputTests P i) x) := by
  have he (i : ℕ) : ∀ᵐ x ∂μ,
      rawRelativeHullCount (m := m) μ R (rawCumulativeOutputTests P i) x ≤
      rawRelativeHullCount (m := m) μ R (rawCumulativeOutputTests P (i+1)) x :=
    rawRelativeHullCount_common_left (m := m) μ R _ _
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact monotone_nat_of_le_succ hx

theorem rawRelativeHullCount_cumulative_dominates (P : ℕ → RawOutputFinitePartition n) (R : Set Ω) :
    ∀ᵐ x ∂μ, ∀ i : ℕ, rawRelativeHullCount (m := m) μ R (P i) x ≤
      rawRelativeHullCount (m := m) μ R (rawCumulativeOutputTests P i) x := by
  apply ae_all_iff.mpr
  intro i
  cases i with
  | zero => exact Filter.Eventually.of_forall (fun _ => le_rfl)
  | succ i => exact rawRelativeHullCount_common_right (m := m) μ R _ _

/-- Over an infinite-rank patch, one actual finite partition reaches
any prescribed number of active cells except for arbitrarily small
base mass. -/
theorem rawRelativeInfiniteRank_large_single_test
    (P : ℕ → RawOutputFinitePartition n) (R : Set Ω) (k : ℕ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ j, μ (rawRelativeInfiniteRank (m := m) μ (rawCumulativeOutputTests P) R \
      {x | k ≤ rawRelativeHullCount (m := m) μ R (rawCumulativeOutputTests P j) x}) < ε := by
  let Q := rawCumulativeOutputTests P
  let H := rawRelativeInfiniteRank (m := m) μ Q R
  let V (j : ℕ) := H \ {x | k ≤ rawRelativeHullCount (m := m) μ R (Q j) x}
  have hm (j : ℕ) : RawMS m (V j) :=
    (rawRelativeInfiniteRank_measurable (m := m) μ Q R).diff
      (rawRelativeHullLevel_measurable (m := m) μ R (Q j) k)
  have hAnti : ∀ᵐ x ∂μ, Antitone (fun j => x ∈ V j) := by
    filter_upwards [rawRelativeHullCount_cumulative_mono (m := m) μ P R] with x hx
    intro i j hij hj
    exact ⟨hj.1,fun hi => hj.2 (hi.trans (hx hij))⟩
  have h0 : (⋂ j, V j) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hx 0).1 k)
    exact (Set.mem_iInter.mp hx j).2 hj
  have he := measure_iInter_of_ae_antitone (μ := μ) hAnti
    (fun j => (hm j).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩
  rw [h0,measure_empty] at he
  exact iInf_lt_iff.mp (he.symm.trans_lt hε)

#print axioms rawRelativeInfiniteRank_finite_cover
#print axioms rawRelativeInfiniteRank_large_single_test
end RelativeInfiniteRank

section FiniteColorAveraging
variable {I : Type*} [Fintype I]

noncomputable def rawAvoidColorings (s : Finset I) (q : ℕ) : Finset (I → Fin (q+1)) := by
  classical
  exact Finset.univ.filter (fun f => ∀ i ∈ s, f i ≠ 0)

/-- Count every coloring which misses zero on the indicated active
cells. This is the independent rare-hit computation using finite
counting, with no stochastic kernel or countable output pasted in. -/
theorem rawAvoidColorings_card (s : Finset I) (q : ℕ) :
    (rawAvoidColorings s q).card = q^s.card * (q+1)^(Fintype.card I - s.card) := by
  classical
  let A (i : I) := {v : Fin (q+1) // i ∈ s → v ≠ 0}
  let e : {f : I → Fin (q+1) // ∀ i ∈ s, f i ≠ 0} ≃ ∀ i, A i :=
    ⟨fun f i => ⟨f.1 i,f.2 i⟩,fun f => ⟨fun i => (f i).1,fun i => (f i).2⟩,
      fun _ => rfl,fun _ => rfl⟩
  have hcard (i : I) : Fintype.card (A i) = if i ∈ s then q else q+1 := by
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi]
      calc
        Fintype.card (A i) = Fintype.card {z : Fin (q+1) // z ≠ 0} :=
          Fintype.card_congr (Equiv.subtypeEquivRight (fun z => by simp [hi]))
        _ = q := by rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin]; omega
    · rw [ite_eq_right hi]
      exact (Fintype.card_congr
        (Equiv.subtypeUnivEquiv (p := fun z : Fin (q+1) => i ∈ s → z ≠ 0)
          (fun _ h => False.elim (hi h)))).trans (Fintype.card_fin _)
  change ((Finset.univ.filter (fun f : I → Fin (q+1) => ∀ i ∈ s, f i ≠ 0))).card = _
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  simp_rw [hcard]
  rw [Finset.prod_ite]
  have h₁ : (Finset.univ : Finset I).filter (· ∈ s) = s := by ext i; simp
  have h₂ : (Finset.univ : Finset I).filter (· ∉ s) = sᶜ := by ext i; simp
  rw [h₁,h₂,Finset.prod_const,Finset.prod_const,Finset.card_compl]

theorem rawAvoidColorings_card_real [DecidableEq I] (s : Finset I) (q : ℕ) :
    ((rawAvoidColorings s q).card : ℝ) =
      (Fintype.card (I → Fin (q+1)) : ℝ) * ((q : ℝ) / (q+1))^s.card := by
  have hp : (q : ℝ)+1 ≠ 0 := by positivity
  have hc : Fintype.card (I → Fin (q+1)) = (q+1)^Fintype.card I := by
    rw [Fintype.card_fun,Fintype.card_fin]
  have hdecomp : s.card + (Fintype.card I - s.card) = Fintype.card I :=
    Nat.add_sub_of_le (Finset.card_le_univ s)
  rw [rawAvoidColorings_card,hc]
  push_cast
  have hp' : ((q : ℝ)+1)^s.card ≠ 0 := pow_ne_zero _ hp
  have hpow : ((q : ℝ)+1)^Fintype.card I =
      ((q : ℝ)+1)^s.card * ((q : ℝ)+1)^(Fintype.card I-s.card) := by
    rw [← pow_add,hdecomp]
  rw [hpow,div_pow]
  field_simp

noncomputable def rawKeepColorings (i : I) (q : ℕ) : Finset (I → Fin (q+1)) := by
  classical
  exact Finset.univ.filter (fun f => f i = 0)

theorem rawKeepColorings_card_real [DecidableEq I] (i : I) (q : ℕ) :
    ((rawKeepColorings i q).card : ℝ) =
      (Fintype.card (I → Fin (q+1)) : ℝ) * (1 / ((q : ℝ)+1)) := by
  classical
  have hp : (q : ℝ)+1 ≠ 0 := by positivity
  have hs : (rawKeepColorings i q).card + (rawAvoidColorings {i} q).card =
      Fintype.card (I → Fin (q+1)) := by
    have h1 : rawKeepColorings i q = (Finset.univ : Finset (I → Fin (q+1))).filter (fun f => f i = 0) := by
      ext f
      simp [rawKeepColorings]
    have h2 : rawAvoidColorings {i} q =
        (Finset.univ : Finset (I → Fin (q+1))).filter (fun f => ¬ f i = 0) := by
      ext f
      simp [rawAvoidColorings]
    rw [h1,h2,Finset.card_filter_add_card_filter_not,Finset.card_univ]
  have hx := congrArg (fun z : ℕ => (z : ℝ)) hs
  push_cast at hx
  rw [rawAvoidColorings_card_real,Finset.card_singleton,pow_one] at hx
  calc
    ((rawKeepColorings i q).card : ℝ) =
        (Fintype.card (I → Fin (q+1)) : ℝ) -
          (Fintype.card (I → Fin (q+1)) : ℝ) * ((q : ℝ)/(q+1)) := by linarith
    _ = _ := by
      generalize (Fintype.card (I → Fin (q+1)) : ℝ) = C
      field_simp
      ring

#print axioms rawAvoidColorings_card_real
#print axioms rawKeepColorings_card_real
end FiniteColorAveraging

section RareRemoval
variable {Ω : Type*} {m n : MeasurableSpace Ω}
variable (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ]

/-- Zero-colored cells are removed by a finite union on Ω, never
by base-dependent selections. -/
def rawRareRemoval (R : Set Ω) (Q : RawOutputFinitePartition n) {q : ℕ}
    (f : Fin Q.width → Fin (q+1)) : Set Ω :=
  ⋃ i : {i : Fin Q.width // f i = 0}, R ∩ Q.cell i.1

theorem rawRareRemoval_measurable {R : Set Ω} (hR : RawMS n R) (Q : RawOutputFinitePartition n) {q : ℕ}
    (f : Fin Q.width → Fin (q+1)) : RawMS n (rawRareRemoval R Q f) :=
  @MeasurableSet.iUnion Ω _ n _ _ (fun i => hR.inter (Q.event i.1))

theorem rawRareRemoval_subset (R : Set Ω) (Q : RawOutputFinitePartition n) {q : ℕ}
    (f : Fin Q.width → Fin (q+1)) : rawRareRemoval R Q f ⊆ R :=
  Set.iUnion_subset (fun _ => inter_subset_left)

theorem rawRareRemoval_skip (R : Set Ω) (Q : RawOutputFinitePartition n) {q : ℕ}
    (f : Fin Q.width → Fin (q+1)) (i : Fin Q.width) (hi : f i ≠ 0) :
    R ∩ Q.cell i ⊆ R \ rawRareRemoval R Q f := by
  intro x hx
  refine ⟨hx.1,fun h => ?_⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
  have hne : i ≠ j.1 := fun he => hi (he ▸ j.2)
  exact Set.disjoint_left.mp (Q.disjoint hne) hx.2 hj.2

/-- The two-loss finite averaging bound in the printed removal argument.
The same output event supplies the hit and leaves an infinite child
when its zero-color choice skips one. -/
theorem rawRelativeInfiniteRank_rareRemoval_average (P : ℕ → RawOutputFinitePartition n)
    (R : Set Ω) (Q : RawOutputFinitePartition n) (q k : ℕ) :
    ∃ f : Fin Q.width → Fin (q+1),
      μ.real (rawRelativeInfiniteRank (m := m) μ P R \
          rawBaseHull (m := m) μ (rawRareRemoval R Q f)) +
        μ.real (rawRelativeInfiniteRank (m := m) μ P R \
          rawRelativeInfiniteRank (m := m) μ P (R \ rawRareRemoval R Q f)) ≤
      μ.real (rawRelativeInfiniteRank (m := m) μ P R \
        {x | k ≤ rawRelativeHullCount (m := m) μ R Q x}) +
        (((q : ℝ)/(q+1))^k + 1/((q : ℝ)+1)) * μ.real (rawRelativeInfiniteRank (m := m) μ P R) := by
  classical
  let _ : MeasurableSpace Ω := m
  let I := Fin Q.width
  let F := I → Fin (q+1)
  let H := rawRelativeInfiniteRank (m := m) μ P R
  let E := H \ {x | k ≤ rawRelativeHullCount (m := m) μ R Q x}
  let D (f : F) := rawRareRemoval R Q f
  let M (f : F) := H \ rawBaseHull (m := m) μ (D f)
  let L (f : F) := H \ rawRelativeInfiniteRank (m := m) μ P (R \ D f)
  let a := (q : ℝ)/(q+1)
  let p := 1/((q : ℝ)+1)
  let N := (Fintype.card F : ℝ)
  let b := μ.real E + (a^k + p) * μ.real H
  have ha : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hp : 0 ≤ p := by positivity
  have hN : 0 ≤ N := by positivity
  have hH : MeasurableSet H := rawRelativeInfiniteRank_measurable (m := m) μ P R
  have hE : MeasurableSet E := hH.diff (rawRelativeHullLevel_measurable (m := m) μ R Q k)
  have hM (f : F) : MeasurableSet (M f) := hH.diff (measurableSet_toMeasurable μ _)
  have hL (f : F) : MeasurableSet (L f) := hH.diff
    (rawRelativeInfiniteRank_measurable (m := m) μ P _)
  have hHit : ∀ᵐ x ∂μ, ∀ f : F, (x ∈ rawBaseHull (m := m) μ (D f)) =
      (x ∈ ⋃ i : {i : I // f i = 0}, rawBaseHull (m := m) μ (R ∩ Q.cell i.1)) :=
    ae_all_iff.mpr (fun f => rawBaseHull_iUnion_ae (m := m) μ (fun i : {i : I // f i = 0} =>
      R ∩ Q.cell i.1))
  have hSkip : ∀ᵐ x ∂μ, ∀ (f : F) (i : I), f i ≠ 0 →
      x ∈ rawRelativeInfiniteRank (m := m) μ P (R ∩ Q.cell i) →
      x ∈ rawRelativeInfiniteRank (m := m) μ P (R \ D f) := by
    refine ae_all_iff.mpr (fun f => ae_all_iff.mpr (fun i => ?_))
    by_cases hi : f i = 0
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (h hi))
    · filter_upwards [rawRelativeInfiniteRank_mono_ae (m := m) μ P (rawRareRemoval_skip R Q f i hi)]
        with x hx hx' h
      exact hx h
  let z (C : Set Ω) : Ω → ℝ := C.indicator (fun _ => 1)
  have hz (C : Set Ω) (hC : MeasurableSet C) : Integrable (z C) μ :=
    (integrable_const (1 : ℝ)).indicator hC
  have hzi (C : Set Ω) (hC : MeasurableSet C) : (∫ x, z C x ∂μ) = μ.real C := by
    rw [show z C = C.indicator (fun _ => (1 : ℝ)) from rfl,integral_indicator hC,
      setIntegral_const,smul_eq_mul,mul_one]
  have hPoint : ∀ᵐ x ∂μ,
      (∑ f : F, (z (M f) x + z (L f) x)) ≤ N * (z E x + (a^k + p) * z H x) := by
    filter_upwards [hHit,hSkip,rawRelativeInfiniteRank_finite_cover (m := m) μ P Q R]
      with x hxHit hxSkip hxCov
    by_cases hxH : x ∈ H
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hxCov hxH)
      have hLoss : (∑ f : F, z (L f) x) ≤ N*p := by
        have hImp (f : F) : x ∈ L f → f i = 0 := by
          intro hf
          by_contra hne
          exact hf.2 (hxSkip f i hne hi)
        calc
          (∑ f : F, z (L f) x) ≤ ∑ f : F, (if f i = 0 then (1:ℝ) else 0) := by
            apply Finset.sum_le_sum
            intro f _
            by_cases hf : x ∈ L f
            · simp [z,hf,hImp f hf]
            · by_cases hfi : f i = 0 <;> simp [z,hf,hfi]
          _ = (rawKeepColorings i q).card := by
            rw [Finset.sum_boole]
            apply congrArg (fun t : Finset F => (t.card : ℝ))
            ext f
            simp [rawKeepColorings]
          _ = N*p := rawKeepColorings_card_real i q
      by_cases hGood : k ≤ rawRelativeHullCount (m := m) μ R Q x
      · let s := rawRelativeHullActive (m := m) μ R Q x
        have hks : k ≤ s.card := (rawRelativeHullCount_filter (m := m) μ R Q x) ▸ hGood
        have hMatch (f : F) : x ∈ M f ↔ ∀ i ∈ s, f i ≠ 0 := by
          refine ⟨fun h i hi hz => ?_,fun hf => ⟨hxH,fun hm => ?_⟩⟩
          · apply h.2
            apply (Iff.of_eq (hxHit f)).mpr
            refine Set.mem_iUnion.mpr ⟨⟨i,hz⟩,?_⟩
            simpa [s,rawRelativeHullActive] using hi
          · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ((Iff.of_eq (hxHit f)).mp hm)
            apply hf i.1 _ i.2
            simpa [s,rawRelativeHullActive] using hi
        have hMiss : (∑ f : F, z (M f) x) ≤ N*a^k := by
          calc
            (∑ f : F, z (M f) x) = ∑ f : F, (if ∀ i ∈ s, f i ≠ 0 then (1:ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro f _
              by_cases hh : x ∈ M f
              · rw [ite_eq_left ((hMatch f).mp hh)]
                exact Set.indicator_of_mem hh _
              · rw [ite_eq_right (fun h => hh ((hMatch f).mpr h))]
                exact Set.indicator_of_notMem hh _
            _ = (rawAvoidColorings s q).card := by
              rw [Finset.sum_boole]
              apply congrArg (fun t : Finset F => (t.card : ℝ))
              ext f
              simp [rawAvoidColorings]
            _ = N*a^s.card := rawAvoidColorings_card_real s q
            _ ≤ N*a^k := by
              let A : ℝ≥0 := ⟨a,ha⟩
              have hA : A ≤ 1 := ha1
              have hpw : A^s.card ≤ A^k := pow_le_pow_right_of_le_one' hA hks
              exact mul_le_mul_of_nonneg_left (show (A : ℝ)^s.card ≤ (A : ℝ)^k by exact_mod_cast hpw) hN
        have hxE : x ∉ E := fun hx => hx.2 hGood
        simp only [Finset.sum_add_distrib,z,Set.indicator_of_notMem hxE,
          Set.indicator_of_mem hxH,zero_add,mul_one,mul_add]
        exact add_le_add hMiss hLoss
      · have hMiss : (∑ f : F, z (M f) x) ≤ N := by
          calc
            (∑ f : F, z (M f) x) ≤ ∑ _f : F, (1:ℝ) := by
              apply Finset.sum_le_sum
              intro f _
              by_cases hf : x ∈ M f <;> simp [z,hf]
            _ = N := by simp [N,nsmul_eq_mul]
        have hxE : x ∈ E := ⟨hxH,hGood⟩
        simp only [Finset.sum_add_distrib,z,Set.indicator_of_mem hxE,
          Set.indicator_of_mem hxH,mul_one]
        calc
          _ ≤ N + N*p := add_le_add hMiss hLoss
          _ ≤ N*(1+(a^k+p)) := by
            rw [mul_add,mul_one]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg ha _)) hN)
    · have hxE : x ∉ E := fun h => hxH h.1
      have hm' (f : F) : x ∉ M f := fun h => hxH h.1
      have hl' (f : F) : x ∉ L f := fun h => hxH h.1
      simp [z,hxH,hxE,hm',hl']
  have hInt := integral_mono_ae
    (integrable_finsetSum _ (fun f _ => (hz _ (hM f)).add (hz _ (hL f))))
    (((hz _ hE).add ((hz _ hH).const_mul (a^k+p))).const_mul N) hPoint
  rw [integral_finsetSum _ (fun f _ => (hz _ (hM f)).add (hz _ (hL f)))] at hInt
  have hi (f : F) : (∫ x, (z (M f) x + z (L f) x) ∂μ) = μ.real (M f) + μ.real (L f) := by
    rw [integral_add (hz _ (hM f)) (hz _ (hL f)),hzi _ (hM f),hzi _ (hL f)]
  change (∑ f : F, (∫ x, z (M f) x + z (L f) x ∂μ)) ≤
    (∫ x, N * (z E x + (a^k+p) * z H x) ∂μ) at hInt
  have hSum : (∑ f : F, (∫ x, z (M f) x + z (L f) x ∂μ)) =
      ∑ f : F, (μ.real (M f) + μ.real (L f)) := Finset.sum_congr rfl (fun f _ => hi f)
  rw [hSum,integral_const_mul,integral_add (hz _ hE) ((hz _ hH).const_mul _),integral_const_mul,
    hzi _ hE,hzi _ hH] at hInt
  by_contra! hBad
  have hB (f : F) : b < μ.real (M f) + μ.real (L f) := hBad f
  have hlt := Finset.sum_lt_sum (fun f (_ : f ∈ (Finset.univ : Finset F)) => (hB f).le)
    ⟨(fun _ => 0),Finset.mem_univ _,hB (fun _ => 0)⟩
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hlt
  exact (not_lt_of_ge hInt) hlt

#print axioms rawRelativeInfiniteRank_rareRemoval_average
end RareRemoval

section ExhaustiveOutput
variable {Ω : Type*} {m n : MeasurableSpace Ω}
variable (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ]

/-- Original outer exhaustivity (the measure application to a raw
nonbase event is its base outer measure), with no weak-topology input. -/
def RawOuterExhaustive (n : MeasurableSpace Ω) : Prop :=
  ∀ U : ℕ → Set Ω, (∀ j, RawMS n (U j)) → Pairwise (Disjoint on U) →
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ j ≥ N, μ (U j) < ε

theorem rawRelativeInfiniteRank_remove (P : ℕ → RawOutputFinitePartition n)
    {R : Set Ω} (hR : RawMS n R) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : Set Ω, RawMS n D ∧ D ⊆ R ∧
      μ.real (rawRelativeInfiniteRank (m := m) μ (rawCumulativeOutputTests P) R \
          rawBaseHull (m := m) μ D) +
        μ.real (rawRelativeInfiniteRank (m := m) μ (rawCumulativeOutputTests P) R \
          rawRelativeInfiniteRank (m := m) μ (rawCumulativeOutputTests P) (R \ D)) < ε := by
  let H := rawRelativeInfiniteRank (m := m) μ (rawCumulativeOutputTests P) R
  obtain ⟨q,hq⟩ := exists_nat_gt (μ.real H / (ε/3))
  let a := (q : ℝ)/(q+1)
  let p := 1/((q : ℝ)+1)
  have ha : 0 ≤ a := by positivity
  have ha1 : a < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hdiv : p * μ.real H < ε/3 := by
    have hw := (div_lt_iff₀ (by positivity : 0 < ε/3)).mp hq
    change (1/((q : ℝ)+1)) * μ.real H < ε/3
    rw [one_div,mul_comm,← div_eq_mul_inv]
    apply (div_lt_iff₀ (by positivity : 0 < (q : ℝ)+1)).mpr
    nlinarith
  have hpow : Tendsto (fun k : ℕ => a^k * μ.real H) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one ha ha1).mul_const (μ.real H)
  obtain ⟨k,hk⟩ := (hpow.eventually (eventually_lt_nhds (show (0:ℝ) < ε/3 by positivity))).exists
  obtain ⟨j,hj⟩ := rawRelativeInfiniteRank_large_single_test (m := m) μ P R k
    (ENNReal.ofReal (ε/3)) (ENNReal.ofReal_pos.mpr (by positivity))
  let Q := rawCumulativeOutputTests P j
  obtain ⟨f,hf⟩ := rawRelativeInfiniteRank_rareRemoval_average (m := m) μ
    (rawCumulativeOutputTests P) R Q q k
  have hj' : μ.real (H \ {x | k ≤ rawRelativeHullCount (m := m) μ R Q x}) < ε/3 := by
    have hx := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hj
    simpa only [measureReal_def,ENNReal.toReal_ofReal (by positivity : 0 ≤ ε/3)] using hx
  refine ⟨rawRareRemoval R Q f,rawRareRemoval_measurable hR Q f,
    rawRareRemoval_subset R Q f,hf.trans_lt ?_⟩
  change μ.real (H \ {x | k ≤ rawRelativeHullCount (m := m) μ R Q x}) +
      (a^k+p)*μ.real H < ε
  rw [add_mul]
  linarith

/-- Positive infinite-rank mass forces an actually disjoint output
sequence of uniformly positive outer mass. The dyadic budget accounts
for both recorded losses at every genuine raw removal. -/
theorem rawRelativeInfiniteRank_disjoint_sequence (P : ℕ → RawOutputFinitePartition n)
    (hpos : 0 < μ (rawRelativeInfiniteRank (m := m) μ (rawCumulativeOutputTests P) univ)) :
    ∃ (U : ℕ → Set Ω) (c : ℝ), 0 < c ∧ (∀ i, RawMS n (U i)) ∧ Pairwise (Disjoint on U) ∧
      ∀ i, c ≤ μ.real (U i) := by
  classical
  let H (R : Set Ω) := rawRelativeInfiniteRank (m := m) μ (rawCumulativeOutputTests P) R
  let w := μ.real (H univ)
  have hw : 0 < w := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  let e (i : ℕ) := (w/4) / (2:ℝ)^i
  have he (i : ℕ) : 0 < e i := by dsimp [e]; positivity
  have he_le (i : ℕ) : e i ≤ w/4 := by
    have hpow : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  let S := {R : Set Ω // RawMS n R}
  choose D hDm hDs hLoss using fun (i : ℕ) (R : S) =>
    rawRelativeInfiniteRank_remove (m := m) μ P R.2 (e i) (he i)
  let R : ℕ → S := Nat.rec ⟨univ,@MeasurableSet.univ Ω n⟩
    (fun i V => ⟨V.1 \ D i V,V.2.diff (hDm i V)⟩)
  let U (i : ℕ) := D i (R i)
  let v (i : ℕ) := w/2 + (w/2)/(2:ℝ)^i
  have hv0 : v 0 = w := by dsimp [v]; ring
  have hV (i : ℕ) : v (i+1) + e i = v i := by
    dsimp [v,e]
    rw [pow_succ]
    field_simp; ring
  have hNext (i : ℕ) : (R (i+1)).1 = (R i).1 \ U i := rfl
  have hR (i : ℕ) : μ.real (H (R i).1) ≥ v i := by
    induction i with
    | zero => exact hv0.le
    | succ i hi =>
      have hz := hLoss i (R i)
      change μ.real (H (R i).1 \ rawBaseHull (m := m) μ (U i)) +
        μ.real (H (R i).1 \ H ((R i).1 \ U i)) < e i at hz
      rw [← hNext i] at hz
      have hl : μ.real (H (R i).1) - μ.real (H (R (i+1)).1) ≤
          μ.real (H (R i).1 \ H (R (i+1)).1) := le_measureReal_sdiff (measure_ne_top _ _)
      have hnp : 0 ≤ μ.real (H (R i).1 \ rawBaseHull (m := m) μ (U i)) := measureReal_nonneg
      have hv := hV i
      linarith
  have hAnti : Antitone (fun i => (R i).1) := antitone_nat_of_succ_le (fun i => by
    rw [hNext i]
    exact sdiff_subset)
  have hDisj : Pairwise (Disjoint on U) := by
    intro i j hij
    have hs (i j : ℕ) (hij : i < j) : Disjoint (U i) (U j) := by
      apply Set.disjoint_left.mpr
      intro x hxi hxj
      have hx := hAnti (Nat.succ_le_of_lt hij) (hDs j (R j) hxj)
      change x ∈ (R (i+1)).1 at hx
      rw [hNext i] at hx
      exact hx.2 hxi
    exact (lt_or_gt_of_ne hij).elim (hs i j) (fun h => (hs j i h).symm)
  refine ⟨U,w/4,by positivity,fun i => hDm i (R i),hDisj,fun i => ?_⟩
  have hz := hLoss i (R i)
  have hnp : 0 ≤ μ.real (H (R i).1 \ H ((R i).1 \ U i)) := measureReal_nonneg
  have hl : μ.real (H (R i).1) - μ.real (rawBaseHull (m := m) μ (U i)) ≤
      μ.real (H (R i).1 \ rawBaseHull (m := m) μ (U i)) := le_measureReal_sdiff (measure_ne_top _ _)
  have hm : μ.real (rawBaseHull (m := m) μ (U i)) = μ.real (U i) :=
    congrArg ENNReal.toReal (@measure_toMeasurable Ω m μ _)
  have hvr : w/2 ≤ v i := le_add_of_nonneg_right (by positivity)
  exact by linarith [hR i,he_le i]

theorem rawOuterExhaustive_finite_hull_rank (hExh : RawOuterExhaustive (m := m) μ n) :
    RawHullCountBoundedAE (m := m) μ n := by
  intro P
  let Q := rawCumulativeOutputTests P
  let H := rawRelativeInfiniteRank (m := m) μ Q univ
  have h0 : μ H = 0 := by
    by_contra hh
    obtain ⟨U,c,hc,hU,hDisj,hLB⟩ := rawRelativeInfiniteRank_disjoint_sequence (m := m) μ P
      (pos_iff_ne_zero.mpr hh)
    obtain ⟨N,hN⟩ := hExh U hU hDisj (ENNReal.ofReal c) (ENNReal.ofReal_pos.mpr hc)
    have hl := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr (hN N le_rfl)
    rw [ENNReal.toReal_ofReal hc.le] at hl
    exact (not_lt_of_ge (hLB N)) hl
  have hn : ∀ᵐ x ∂μ, x ∉ H := by
    classical
    apply ae_iff.mpr
    rw [show {a | ¬ a ∉ H} = H by ext x; simp only [mem_ofPred_eq,not_not]]
    exact h0
  filter_upwards [hn,rawRelativeHullCount_cumulative_dominates (m := m) μ P univ] with x hx hDom
  obtain ⟨b,hb⟩ := Classical.not_not.mp
    (mt (rawRelativeInfiniteRank_spec (m := m) μ Q univ x).mpr hx)
  refine ⟨b,?_⟩
  rintro z ⟨i,rfl⟩
  change rawFiniteHullCount (m := m) μ (P i) x ≤ b
  rw [← rawRelativeHullCount_univ (m := m) μ (P i)]
  exact (hDom i).trans (hb (Set.mem_range_self i))

/-- The exact raw exhaustivity-to-CA-and-generation implication of
§11.7, excluding the separate Banach-weak assertion. -/
theorem rawSigmaJoin_of_outer_exhaustive (hExh : RawOuterExhaustive (m := m) μ n) :
    ∃ b : RawFiniteBlocks m n,
      (∀ (i : b.Index) (U : Set Ω), RawMS (m ⊔ n) U →
        ∃ (M Z : Set Ω), RawMS m M ∧ RawMS m Z ∧ μ Z = 0 ∧
          ∀ x ∉ Z, (x ∈ b.cell i ∩ U ↔ x ∈ b.cell i ∩ M)) ∧
      (∀ d : FinitePositiveEventCharge (rawSigmaAlgebra (m ⊔ n)),
        (∀ Z (hZ : RawMS m Z), rawSigmaValue d Z ((le_sup_left : m ≤ m ⊔ n) _ hZ) = μ Z) →
        @RawChargeCountablyAdditive Ω (m ⊔ n) d) ∧
      MeasurableSpace.generateFrom (rawRelativeCompletedEvents (m := m) μ (m ⊔ n) ∪
        Set.range b.cell) = m ⊔ n :=
  rawSigmaJoin_of_finite_hull_rank (m := m) μ (rawOuterExhaustive_finite_hull_rank (m := m) μ hExh)

#print axioms rawRelativeInfiniteRank_remove
#print axioms rawRelativeInfiniteRank_disjoint_sequence
#print axioms rawOuterExhaustive_finite_hull_rank
#print axioms rawSigmaJoin_of_outer_exhaustive
/-- The raw charge obtained by taking the given measure on its base
events. Its ambient domain is not the extension sigma algebra. -/
def rawBaseMeasureCharge : FinitePositiveEventCharge (rawSigmaAlgebra m) where
  value U := μ U.1
  empty := measure_empty
  finite_univ := measure_ne_top _ _
  add_disjoint _U V h := measure_union h V.2

/-- Exactly parts (i) and (ii) of the printed sigma-join theorem.
The generation corollary is rawSigmaJoin_of_outer_exhaustive. -/
theorem rawSigmaJoin_outer_exhaustive_iff_allCA :
    RawOuterExhaustive (m := m) μ n ↔
      ∀ d : FinitePositiveEventCharge (rawSigmaAlgebra (m ⊔ n)),
        (∀ Z (hZ : RawMS m Z), rawSigmaValue d Z ((le_sup_left : m ≤ m ⊔ n) _ hZ) = μ Z) →
        @RawChargeCountablyAdditive Ω (m ⊔ n) d := by
  constructor
  · intro h
    obtain ⟨_,_,hf,_⟩ := rawSigmaJoin_of_outer_exhaustive (m := m) μ h
    exact hf
  · intro h U hU hd ε hε
    let A := rawSigmaAlgebra m
    let C : FinitePositiveEventCharge A := rawBaseMeasureCharge (m := m) μ
    let hEmb : A.events ⊆ (rawSigmaAlgebra (m ⊔ n)).events :=
      fun Z hZ => (le_sup_left : m ≤ m ⊔ n) Z hZ
    let V (j : ℕ) : (rawSigmaAlgebra (m ⊔ n)).Event :=
      ⟨U j,(le_sup_right : n ≤ m ⊔ n) _ (hU j)⟩
    obtain ⟨N,hN⟩ := @rawCharge_allCA_outer_exhaustive Ω A C (m ⊔ n) hEmb
      (fun d hm => h d (fun Z hZ => hm ⟨Z,hZ⟩)) V hd ε hε
    refine ⟨N,fun j hj => ?_⟩
    have he : μ (U j) = ⨅ (Z : A.Event) (_ : (V j).1 ⊆ Z.1), C.value Z :=
      (@measure_toMeasurable Ω m μ (U j)).symm.trans (rawBaseHull_outer (m := m) μ (U j))
    exact he.trans_lt (hN j hj)

#print axioms rawSigmaJoin_outer_exhaustive_iff_allCA

end ExhaustiveOutput

end InvariantsAndUniversality.MeasureGeometry


namespace Phi26
open Set Filter MeasureTheory
open scoped Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def boundedFunctionals (R : ℝ) : Set (E → ℝ) :=
  { f | (∀ x y, f (x + y) = f x + f y) ∧
        (∀ (a : ℝ) x, f (a • x) = a * f x) ∧
        (∀ x, f x ∈ Icc (- (R * ‖x‖)) (R * ‖x‖)) }

theorem boundedFunctionals_compact (R : ℝ) :
    IsCompact (boundedFunctionals (E := E) R) := by
  have hc : IsCompact {f : E → ℝ | ∀ x, f x ∈ Icc (-(R * ‖x‖)) (R * ‖x‖)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  have ha : IsClosed { f : E → ℝ | ∀ x y, f (x + y) = f x + f y } := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))
  have hs : IsClosed { f : E → ℝ | ∀ (a : ℝ) x, f (a • x) = a * f x } := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun x =>
      isClosed_eq (continuous_apply (a • x)) (continuous_const.mul (continuous_apply x))
  convert (hc.inter_right ha).inter_right hs using 1
  ext f
  simp only [boundedFunctionals, mem_inter_iff, mem_ofPred_eq]
  tauto

theorem boundedFunctionals_iff (R : ℝ) (hR : 0 ≤ R) (f : E → ℝ) :
    f ∈ boundedFunctionals R ↔ ∃ L : StrongDual ℝ E, ‖L‖ ≤ R ∧ ⇑L = f := by
  constructor
  · rintro ⟨hadd, hsmul, hbd⟩
    let fl : E →ₗ[ℝ] ℝ := { toFun := f, map_add' := hadd, map_smul' := hsmul }
    have hb (x : E) : ‖fl x‖ ≤ R * ‖x‖ := by
      exact abs_le.mpr (hbd x)
    exact ⟨fl.mkContinuous R hb, ContinuousLinearMap.opNorm_le_bound _ hR hb, rfl⟩
  · rintro ⟨L, hL, rfl⟩
    refine ⟨fun x y => L.map_add x y, fun a x => L.map_smul a x, fun x => ?_⟩
    exact abs_le.mp (L.le_of_opNorm_le hL x)

theorem exists_boundedFunctional_of_finite (R : ℝ) (hR : 0 ≤ R) {ι : Type*}
    (x : ι → E) (v : ι → ℝ)
    (h : ∀ s : Finset ι, ∀ ε > (0 : ℝ), ∃ L : StrongDual ℝ E,
       ‖L‖ ≤ R ∧ ∀ i ∈ s, |L (x i) - v i| ≤ ε) :
    ∃ L : StrongDual ℝ E, ‖L‖ ≤ R ∧ ∀ i, L (x i) = v i := by
  classical
  let D (p : ι × {ε : ℝ // 0 < ε}) := { f : E → ℝ | |f (x p.1) - v p.1| ≤ p.2.1 }
  have hD (p) : IsClosed (D p) :=
    isClosed_Iic.preimage (((continuous_apply (x p.1)).sub continuous_const).abs)
  have hF : ¬ Disjoint (boundedFunctionals (E := E) R) (⋂ p, D p) := by
    intro hd
    obtain ⟨s, hs⟩ := (boundedFunctionals_compact (E := E) R).elim_finite_subfamily_closed D hD hd
    have hlow (u : Finset (ι × {ε : ℝ // 0 < ε})) :
        ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ u, ε ≤ p.2.1 := by
      induction u using Finset.induction_on with
      | empty => exact ⟨1, zero_lt_one, by simp⟩
      | @insert a s ha ih =>
        obtain ⟨ε, he, hb⟩ := ih
        refine ⟨min ε a.2.1, lt_min he a.2.2, ?_⟩
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hb _ hp)
    obtain ⟨ε, he, hb⟩ := hlow s
    obtain ⟨L, hL, hLs⟩ := h (s.image Prod.fst) ε he
    have hbL : (⇑L : E → ℝ) ∈ boundedFunctionals R := (boundedFunctionals_iff R hR _).mpr ⟨L,hL,rfl⟩
    have hdL : (⇑L : E → ℝ) ∈ ⋂ i ∈ s, D i := by
      simp only [mem_iInter]
      intro p hp
      exact (hLs _ (Finset.mem_image_of_mem _ hp)).trans (hb p hp)
    exact Set.disjoint_left.mp hs hbL hdL
  obtain ⟨f,hf,hfv⟩ := Set.not_disjoint_iff.mp hF
  obtain ⟨L,hL,rfl⟩ := (boundedFunctionals_iff R hR _).mp hf
  refine ⟨L,hL,fun i => ?_⟩
  by_contra hne
  have hpos : 0 < |L (x i) - v i| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hh := mem_iInter.mp hfv (i,⟨|L (x i) - v i| / 2, half_pos hpos⟩)
  exact (not_le_of_gt (half_lt_self hpos)) hh

end Phi26

namespace Phi26
set_option maxSynthPendingDepth 5
open Set Filter MeasureTheory
open scoped Topology ENNReal
variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]

noncomputable def radonIntegralDual (μ : Measure K) [IsFiniteMeasure μ] :
    (C(K,ℝ) →L[ℝ] ℝ) :=
  (show C(K,ℝ) →ₗ[ℝ] ℝ from
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g =>
        integral_add (f.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      map_smul' := fun a f => integral_smul a (fun x => f x) }).mkContinuous
    (μ.real univ) fun f => by
      change ‖∫ x, f x ∂μ‖ ≤ μ.real univ * ‖f‖
      simpa [mul_comm] using norm_integral_le_of_norm_le_const
        (μ := μ) (Filter.Eventually.of_forall f.norm_coe_le_norm)

omit [T2Space K] in
@[simp] theorem radonIntegralDual_apply (μ : Measure K) [IsFiniteMeasure μ] (f : C(K, ℝ)) :
    radonIntegralDual μ f = ∫ x, f x ∂μ := rfl

noncomputable def radonBanachWeak (μ : Measure K) [IsFiniteMeasure μ] :
    WeakSpace ℝ ((C(K,ℝ) →L[ℝ] ℝ)) := toWeakSpace ℝ _ (radonIntegralDual μ)

theorem someDualApprox (B : Set K) (hB : MeasurableSet B) {ι : Type*}
    (μ : ι → Measure K) [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).Regular]
    (s : Finset ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : C(K,ℝ), ‖f‖ ≤ 1 ∧ ∀ i ∈ s,
      |(∫ x, f x ∂μ i) - (μ i).real B| ≤ ε := by
  classical
  have he : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hC (i) : ∃ C, C ⊆ B ∧ IsCompact C ∧ μ i B < μ i C + ENNReal.ofReal ε :=
    hB.exists_isCompact_lt_add (by finiteness) he
  have hU (i) : ∃ U, U ⊇ B ∧ IsOpen U ∧ μ i U ≤ μ i B + ENNReal.ofReal ε :=
    B.exists_isOpen_le_add (μ i) he
  choose C hCB hCc hCl using hC
  choose U hBU hUo hUl using hU
  let C' : Set K := ⋃ i : s, C i.1
  let U' : Set K := ⋂ i : s, U i.1
  have hC' : IsCompact C' := isCompact_iUnion fun i => hCc i.1
  have hU' : IsOpen U' := isOpen_iInter_of_finite fun i => hUo i.1
  have hCU : C' ⊆ U' := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iInter.mpr (fun j => hBU j.1 (hCB i.1 hi))
  obtain ⟨f,hf1,_,hfs,hf01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hC' hU' hCU
  refine ⟨f, (ContinuousMap.norm_le f zero_le_one).mpr fun x =>
    abs_le.mpr ⟨(by linarith [(hf01 x).1]), (hf01 x).2⟩, ?_⟩
  intro i hi
  have hcf (x) : (C i).indicator (fun _ : K => (1:ℝ)) x ≤ f x := by
    by_cases hx : x ∈ C i
    · have h := hf1 (mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩)
      simpa [hx] using h.ge
    · simpa [hx] using (hf01 x).1
  have hfu (x) : f x ≤ (U i).indicator (fun _ : K => (1:ℝ)) x := by
    by_cases hx : x ∈ U i
    · simpa [hx] using (hf01 x).2
    · have hzero : f x = 0 := image_eq_zero_of_notMem_tsupport
        (fun hm => hx (mem_iInter.mp (hfs hm) ⟨i,hi⟩))
      simp [hx,hzero]
  have hfint := f.continuous.integrable_of_hasCompactSupport
    (μ := μ i) (HasCompactSupport.of_compactSpace _)
  have hlo : (μ i).real (C i) ≤ ∫ x, f x ∂μ i := by
    rw [← integral_indicator_one (hCc i).measurableSet]
    exact integral_mono ((integrable_const (1:ℝ)).indicator (hCc i).measurableSet) hfint hcf
  have hhi : (∫ x, f x ∂μ i) ≤ (μ i).real (U i) := by
    rw [← integral_indicator_one (hUo i).measurableSet]
    exact integral_mono hfint ((integrable_const (1:ℝ)).indicator (hUo i).measurableSet) hfu
  have hlo' : (μ i).real B < (μ i).real (C i) + ε := by
    have ht := ENNReal.toReal_strict_mono (by finiteness : μ i (C i) + ENNReal.ofReal ε ≠ ∞)
      (hCl i)
    simpa [measureReal_def, ENNReal.toReal_add, ENNReal.toReal_ofReal hε.le, measure_ne_top] using ht
  have hhi' : (μ i).real (U i) ≤ (μ i).real B + ε := by
    have ht := ENNReal.toReal_mono (by finiteness : μ i B + ENNReal.ofReal ε ≠ ∞) (hUl i)
    simpa [measureReal_def, ENNReal.toReal_add, ENNReal.toReal_ofReal hε.le, measure_ne_top] using ht
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem radonEvent_bidual (B : Set K) (hB : MeasurableSet B) {ι : Type*}
    (μ : ι → Measure K) [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).Regular] :
    ∃ L : ((C(K,ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ), ‖L‖ ≤ 1 ∧
      ∀ i, L (radonIntegralDual (μ i)) = (μ i).real B := by
  apply exists_boundedFunctional_of_finite 1 zero_le_one
  intro s ε hε
  obtain ⟨f, hf, happ⟩ := someDualApprox B hB μ s ε hε
  let L : ((C(K,ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ) := ContinuousLinearMap.apply ℝ ℝ f
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => by
    change ‖g f‖ ≤ 1 * ‖g‖
    simpa [mul_comm] using g.le_of_opNorm_le (le_refl ‖g‖) f |>.trans
      (mul_le_mul_of_nonneg_left hf (norm_nonneg g))
  exact ⟨L, hL, fun i hi => happ i hi⟩

end Phi26

namespace Phi26
open Set Filter MeasureTheory
open scoped Topology ENNReal
set_option maxSynthPendingDepth 5
variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]

theorem radonBanachWeak_uniform_continuity_at_empty {ι : Type*}
    (μ : ι → Measure K) [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).Regular]
    (hcompact : IsCompact (Set.range (fun i => radonBanachWeak (μ i))))
    (T : ℕ → Set K) (hT : ∀ n, MeasurableSet (T n)) (hmono : Antitone T)
    (hempty : (⋂ n, T n) = ∅) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i, (μ i).real (T n) < ε := by
  classical
  choose L hLn hL using (fun n => radonEvent_bidual (T n) (hT n) μ)
  let D (n : ℕ) : Set (WeakSpace ℝ ((C(K,ℝ) →L[ℝ] ℝ))) :=
    { f | ε ≤ L n f }
  have hc (n) : IsClosed (D n) :=
    isClosed_Ici.preimage (WeakBilin.eval_continuous (topDualPairing ℝ _).flip (L n))
  have hd : Disjoint (Set.range (fun i => radonBanachWeak (μ i))) (⋂ n, D n) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ h
    have ht0 := tendsto_measure_iInter_atTop (μ := μ i) (fun n => (hT n).nullMeasurableSet)
      hmono ⟨0, by finiteness⟩
    rw [hempty, measure_empty] at ht0
    have ht : Tendsto (fun n => (μ i).real (T n)) atTop (𝓝 0) := by
      simpa [measureReal_def, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht0
    obtain ⟨n,hn⟩ := ((tendsto_order.mp ht).2 ε hε).exists
    have hh : ε ≤ L n (radonIntegralDual (μ i)) := mem_iInter.mp h n
    exact (not_le_of_gt hn) (hL n i ▸ hh)
  obtain ⟨u,hu⟩ := hcompact.elim_finite_subfamily_closed D hc hd
  refine ⟨u.sup id, fun n hn i => ?_⟩
  by_contra! hni
  have ht : radonBanachWeak (μ i) ∈ ⋂ j ∈ u, D j := by
    simp only [mem_iInter]
    intro j hj
    change ε ≤ L j (radonIntegralDual (μ i))
    rw [hL]
    exact hni.trans (measureReal_mono (hmono (le_trans (Finset.le_sup (f := id) hj) hn)))
  exact Set.disjoint_left.mp hu (Set.mem_range_self i) ht

end Phi26

namespace Phi26
open Set Filter MeasureTheory
open scoped Topology ENNReal
set_option maxSynthPendingDepth 5
variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]

theorem radonBanachWeak_uniform_disjoint {ι : Type*}
    (μ : ι → Measure K) [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).Regular]
    (hcompact : IsCompact (Set.range (fun i => radonBanachWeak (μ i))))
    (C : ℕ → Set K) (hC : ∀ n, MeasurableSet (C n)) (hd : Pairwise (Disjoint on C))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i, (μ i).real (C n) < ε := by
  let T (k : ℕ) := ⋃ j : {j : ℕ // k ≤ j}, C j.1
  have hT (k) : MeasurableSet (T k) := MeasurableSet.iUnion fun j => hC j.1
  have hmono : Antitone T := by
    intro n m hnm x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨j.1,hnm.trans j.2⟩,hj⟩
  have hempty : (⋂ k, T k) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (mem_iInter.mp hx 0)
    obtain ⟨j,hj⟩ := mem_iUnion.mp (mem_iInter.mp hx (i.1 + 1))
    exact Set.disjoint_left.mp (hd (Nat.ne_of_lt (lt_of_lt_of_le (Nat.lt_succ_self _) j.2))) hi hj
  obtain ⟨N,hN⟩ := radonBanachWeak_uniform_continuity_at_empty μ hcompact T hT hmono hempty ε hε
  refine ⟨N,fun n hn i => ?_⟩
  have hincl : C n ⊆ T n := fun _ hx => mem_iUnion.mpr ⟨⟨n,le_rfl⟩,hx⟩
  exact (measureReal_mono hincl).trans_lt (hN n hn i)

end Phi26

open MeasureTheory Set Function Topology
open scoped ENNReal
namespace InvariantsAndUniversality.MeasureGeometry
set_option maxSynthPendingDepth 5
set_option maxHeartbeats 480000
variable {Ω : Type*}
local instance phase26StoneBorel (A : ConcreteSetAlgebra Ω) :
    MeasurableSpace (RawStoneSpace A) := borel _
local instance (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩

variable {A B : ConcreteSetAlgebra Ω} (c : FinitePositiveEventCharge A)
    (hAB : A.events ⊆ B.events)

abbrev RawChargeExtensions :=
  {d : FinitePositiveEventCharge B // RawChargeExtends c hAB d}

noncomputable def rawExtensionBanachWeakBody :
    Set (WeakSpace ℝ (C(RawStoneSpace B,ℝ) →L[ℝ] ℝ)) :=
  Set.range (fun d : RawChargeExtensions c hAB =>
    Phi26.radonBanachWeak ((rawChargeRadon d.1).1 : Measure (RawStoneSpace B)))

theorem rawCharge_weakCompact_outerExhaustive
    (hw : IsCompact (rawExtensionBanachWeakBody c hAB))
    (U : ℕ → B.Event) (hd : Pairwise (Disjoint on fun n => (U n).1))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ N, ∀ j ≥ N, (⨅ (M : A.Event) (_ : (U j).1 ⊆ M.1), c.value M) < ε := by
  classical
  let ν (d : RawChargeExtensions c hAB) : Measure (RawStoneSpace B) := (rawChargeRadon d.1).1
  let (d : RawChargeExtensions c hAB) : IsFiniteMeasure (ν d) := (rawChargeRadon d.1).1.2
  let (d : RawChargeExtensions c hAB) : (ν d).Regular := (rawChargeRadon d.1).2
  let C (j : ℕ) := rawStoneHat B (U j)
  have hC (j) : MeasurableSet (C j) := (rawStoneHat_isClopen B (U j)).isClosed.measurableSet
  have hCd : Pairwise (Disjoint on C) := by
    intro i j hij
    have hinc : (U i).1 ⊆ (U j).1ᶜ := fun x hx hy => Set.disjoint_left.mp (hd hij) hx hy
    have he := (rawStoneHat_order_iff B (U i) ⟨(U j).1ᶜ,B.compl_mem (U j).2⟩).mpr hinc
    rw [rawStoneHat_compl] at he
    exact Set.disjoint_left.mpr (fun x hx => he hx)
  by_cases ht : ε = ∞
  · refine ⟨0,fun j _ => ?_⟩
    obtain ⟨d,_,he⟩ := (rawCharge_max_extension_value c hAB (U j)).1
    rw [ht,← he]
    exact (d.finite _).lt_top
  have hr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' ht
  obtain ⟨N,hN⟩ := Phi26.radonBanachWeak_uniform_disjoint ν hw C hC hCd ε.toReal hr
  refine ⟨N,fun j hj => ?_⟩
  obtain ⟨d,he,heq⟩ := (rawCharge_max_extension_value c hAB (U j)).1
  rw [← heq]
  rw [← rawChargeRadon_hat d (U j)]
  exact (ENNReal.toReal_lt_toReal (by finiteness) ht).mp (hN j hj ⟨d,he⟩)

variable {m n : MeasurableSpace Ω}
variable (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ]

theorem rawSigmaJoin_outer_exhaustive_of_banachWeakCompact
    (h : IsCompact (rawExtensionBanachWeakBody (rawBaseMeasureCharge μ)
      (B := rawSigmaAlgebra (m ⊔ n)) (fun _ hZ => (le_sup_left : m ≤ m ⊔ n) _ hZ))) :
    RawOuterExhaustive (m := m) μ n := by
  intro U hU hd ε hε
  let V (j : ℕ) : (rawSigmaAlgebra (m ⊔ n)).Event :=
    ⟨U j,(le_sup_right : n ≤ m ⊔ n) _ (hU j)⟩
  obtain ⟨N,hN⟩ := rawCharge_weakCompact_outerExhaustive _ _ h V hd ε hε
  exact ⟨N,fun j hj => ((@measure_toMeasurable Ω m μ (U j)).symm.trans
    (rawBaseHull_outer (m := m) μ (U j))).trans_lt (hN j hj)⟩


theorem rawSigmaJoin_allCA_of_banachWeakCompact
    (h : IsCompact (rawExtensionBanachWeakBody (rawBaseMeasureCharge μ)
      (B := rawSigmaAlgebra (m ⊔ n)) (fun _ hZ => (le_sup_left : m ≤ m ⊔ n) _ hZ))) :
    ∀ d : FinitePositiveEventCharge (rawSigmaAlgebra (m ⊔ n)),
      (∀ Z (hZ : RawMS m Z), rawSigmaValue d Z ((le_sup_left : m ≤ m ⊔ n) _ hZ) = μ Z) →
        @RawChargeCountablyAdditive Ω (m ⊔ n) d :=
  (rawSigmaJoin_outer_exhaustive_iff_allCA (m := m) (n := n) μ).mp
    (rawSigmaJoin_outer_exhaustive_of_banachWeakCompact (n := n) μ h)

#print axioms Phi26.boundedFunctionals_compact
#print axioms Phi26.radonEvent_bidual
#print axioms Phi26.radonBanachWeak_uniform_disjoint
#print axioms rawCharge_weakCompact_outerExhaustive
#print axioms rawSigmaJoin_allCA_of_banachWeakCompact
#print axioms rawSigmaJoin_outer_exhaustive_of_banachWeakCompact
end InvariantsAndUniversality.MeasureGeometry


namespace Phi27
open Set Filter MeasureTheory
open scoped Topology ENNReal
set_option maxSynthPendingDepth 5
variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
variable (η : Measure K) [IsFiniteMeasure η]

omit [T2Space K] [IsFiniteMeasure η] in
private theorem integrable_mul_test {h : K → ℝ} (hh : Integrable h η) (g : C(K,ℝ)) :
    Integrable (fun x => h x * g x) η := by
  simpa only [mul_comm] using hh.bdd_mul g.continuous.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall g.norm_coe_le_norm)

omit [T2Space K] [IsFiniteMeasure η] in
theorem integral_density_test_norm_le {h : K → ℝ} (hh : Integrable h η) (g : C(K,ℝ)) :
    ‖∫ x, h x * g x ∂η‖ ≤ (∫ x, ‖h x‖ ∂η) * ‖g‖ := by
  calc
    _ ≤ ∫ x, ‖h x * g x‖ ∂η := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖h x‖ * ‖g‖ ∂η :=
      integral_mono (integrable_mul_test η hh g).norm (hh.norm.mul_const _) (fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) (norm_nonneg _))
    _ = _ := integral_mul_const _ _

noncomputable def densityDual (h : K → ℝ) (hh : Integrable h η) : C(K,ℝ) →L[ℝ] ℝ :=
  (show C(K,ℝ) →ₗ[ℝ] ℝ from
    { toFun := fun g => ∫ x, h x * g x ∂η
      map_add' := fun g j => by
        change (∫ x, h x * (g x + j x) ∂η) = _
        simpa only [mul_add] using integral_add (integrable_mul_test η hh g)
          (integrable_mul_test η hh j)
      map_smul' := fun a g => by
        change (∫ x, h x * (a * g x) ∂η) = a * ∫ x, h x * g x ∂η
        simpa only [mul_left_comm (h _) a] using integral_const_mul a (fun x => h x * g x) })
    |>.mkContinuous (∫ x, ‖h x‖ ∂η) (integral_density_test_norm_le η hh)

omit [T2Space K] [IsFiniteMeasure η] in
@[simp] theorem densityDual_apply (h : K → ℝ) (hh : Integrable h η) (g : C(K,ℝ)) :
    densityDual η h hh g = ∫ x, h x * g x ∂η := rfl

omit [T2Space K] [IsFiniteMeasure η] in
theorem densityDual_norm_bound (h : K → ℝ) (hh : Integrable h η) :
    ‖densityDual η h hh‖ ≤ ∫ x, ‖h x‖ ∂η :=
  ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _)
    (integral_density_test_norm_le η hh)

omit [T2Space K] [IsFiniteMeasure η] in
theorem densityDual_sub (h g : K → ℝ) (hh : Integrable h η) (hg : Integrable g η) :
    densityDual η h hh - densityDual η g hg = densityDual η (h-g) (hh.sub hg) := by
  ext f
  simp only [_root_.sub_apply, densityDual_apply, Pi.sub_apply, sub_mul]
  rw [integral_sub (integrable_mul_test η hh f) (integrable_mul_test η hg f)]

omit [T2Space K] in
theorem densityDual_rnDeriv (ρ : Measure K) [IsFiniteMeasure ρ] (hρ : ρ ≪ η) :
    densityDual η (fun x => (ρ.rnDeriv η x).toReal)
      (by simpa using Measure.integrableOn_toReal_rnDeriv (ν := η) (s := univ) (measure_ne_top ρ univ)) =
      Phi26.radonIntegralDual ρ := by
  ext g
  exact integral_toReal_rnDeriv_mul hρ

noncomputable def continuousWeightDual : C(K,ℝ) →ₗ[ℝ] (C(K,ℝ) →L[ℝ] ℝ) where
  toFun g := densityDual η g (g.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
  map_add' f g := by
    ext j
    simp only [densityDual_apply, ContinuousMap.add_apply, add_mul, _root_.add_apply]
    rw [integral_add (integrable_mul_test η (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) j) (integrable_mul_test η
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) j)]
  map_smul' a f := by
    ext g
    simp [densityDual_apply, smul_eq_mul, mul_assoc, integral_const_mul]

end Phi27

namespace Phi27
open Set Filter MeasureTheory
open scoped Topology ENNReal CompactlySupported
set_option maxSynthPendingDepth 5
variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]

theorem radonMeasure_le_of_unitTests (lam η : Measure K) [IsFiniteMeasure lam]
    [IsFiniteMeasure η] [lam.Regular] [η.Regular] {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : C(K,ℝ), (∀ x, 0 ≤ f x) → (∫ x, f x ∂lam) ≤ C * ∫ x, f x ∂η) :
    lam ≤ ENNReal.ofReal C • η := by
  classical
  refine Measure.le_iff.mpr fun B hB => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  have bfin : ENNReal.ofReal C * η B ≠ ∞ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) bfin).mp ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
  change lam.real B ≤ C * η.real B
  by_contra! hbad
  let ε : ℝ := (lam.real B - C * η.real B) / (2 * (1+C))
  have he : 0 < ε := div_pos (sub_pos.mpr hbad) (by positivity)
  have he' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨A,hAB,hAc,hAl⟩ := hB.exists_isCompact_lt_add (μ := lam) (by finiteness) he'
  obtain ⟨U,hBU,hUo,hUl⟩ := B.exists_isOpen_le_add η he'
  obtain ⟨f,hfA,_,hfs,hf01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hAc hUo (hAB.trans hBU)
  have hAf (x) : A.indicator (fun _ : K => (1:ℝ)) x ≤ f x := by
    by_cases hx : x ∈ A
    · have hh := hfA hx
      simpa [hx] using hh.ge
    · simpa [hx] using (hf01 x).1
  have hfu (x) : f x ≤ U.indicator (fun _ : K => (1:ℝ)) x := by
    by_cases hx : x ∈ U
    · simpa [hx] using (hf01 x).2
    · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (hfs hm))
      simp [hx,hz]
  have hlo : lam.real A ≤ ∫ x, f x ∂lam := by
    rw [← integral_indicator_one hAc.measurableSet]
    exact integral_mono ((integrable_const (1:ℝ)).indicator hAc.measurableSet)
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hAf
  have hhi : (∫ x, f x ∂η) ≤ η.real U := by
    rw [← integral_indicator_one hUo.measurableSet]
    exact integral_mono (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((integrable_const (1:ℝ)).indicator hUo.measurableSet) hfu
  have hlo' : lam.real B < lam.real A + ε := by
    have ht := ENNReal.toReal_strict_mono (by finiteness : lam A + ENNReal.ofReal ε ≠ ∞) hAl
    simpa [measureReal_def, ENNReal.toReal_add, ENNReal.toReal_ofReal he.le, measure_ne_top] using ht
  have hhi' : η.real U ≤ η.real B + ε := by
    have ht := ENNReal.toReal_mono (by finiteness : η B + ENNReal.ofReal ε ≠ ∞) hUl
    simpa [measureReal_def, ENNReal.toReal_add, ENNReal.toReal_ofReal he.le, measure_ne_top] using ht
  have hfin := hlo.trans ((h f (fun x => (hf01 x).1)).trans (mul_le_mul_of_nonneg_left
    (hhi.trans hhi') hC))
  have heq : ε * (2 * (1+C)) = lam.real B - C * η.real B :=
    div_mul_cancel₀ _ (by positivity)
  nlinarith

variable (η : Measure K) [IsFiniteMeasure η] [η.Regular]
variable (Φ : (C(K,ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ)

theorem exists_dominated_riesz_measure :
    ∃ (lam : Measure K) (_ : IsFiniteMeasure lam), lam.Regular ∧
      lam ≤ ENNReal.ofReal (2 * ‖Φ‖) • η ∧
      ∀ g : C(K,ℝ), ∫ x, g x ∂lam =
        Φ (continuousWeightDual η g) + ‖Φ‖ * (∫ x, g x ∂η) := by
  let ℓ : C(K,ℝ) →ₗ[ℝ] ℝ :=
    Φ.toLinearMap.comp (continuousWeightDual η) +
      ‖Φ‖ • (Phi26.radonIntegralDual η).toLinearMap
  let ℓc : C_c(K,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ℓ g.toContinuousMap
      map_add' := fun f g => ℓ.map_add f.toContinuousMap g.toContinuousMap
      map_smul' := fun a g => ℓ.map_smul a g.toContinuousMap }
  have hbound (g : C(K,ℝ)) (hg : ∀ x, 0 ≤ g x) :
      |Φ (continuousWeightDual η g)| ≤ ‖Φ‖ * ∫ x, g x ∂η := by
    have hNorm := densityDual_norm_bound η g
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hAbs : (fun x => ‖g x‖) = fun x => g x := funext fun x => abs_of_nonneg (hg x)
    rw [hAbs] at hNorm
    exact (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hNorm (norm_nonneg _))
  have hpos (g : C_c(K,ℝ)) (hg : 0 ≤ g) : 0 ≤ ℓc g := by
    have hb := (abs_le.mp (hbound g.toContinuousMap hg)).1
    change 0 ≤ Φ (continuousWeightDual η g.toContinuousMap) + ‖Φ‖ * ∫ x, g.toContinuousMap x ∂η
    linarith
  let F : C_c(K,ℝ) →ₚ[ℝ] ℝ := ⟨ℓc, by
    intro f g hfg
    change ℓc f ≤ ℓc g
    simpa only [map_sub, sub_nonneg] using hpos (g-f) (sub_nonneg.mpr hfg)⟩
  let lam := RealRMK.rieszMeasure F
  let : IsFiniteMeasure lam := ⟨isCompact_univ.measure_lt_top⟩
  let : lam.Regular := RealRMK.regular_rieszMeasure F
  have hr (g : C(K,ℝ)) : ∫ x, g x ∂lam =
      Φ (continuousWeightDual η g) + ‖Φ‖ * ∫ x, g x ∂η :=
    RealRMK.integral_rieszMeasure F (CompactlySupportedContinuousMap.continuousMapEquiv g)
  refine ⟨lam,inferInstance,inferInstance,radonMeasure_le_of_unitTests lam η
    (by positivity) ?_,hr⟩
  intro g hg
  rw [hr]
  linarith [(abs_le.mp (hbound g hg)).2]

end Phi27

namespace Phi27
open Set Filter MeasureTheory
open scoped Topology ENNReal CompactlySupported
set_option maxSynthPendingDepth 5
variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]

omit [T2Space K] [TopologicalSpace K] [CompactSpace K] [BorelSpace K] in
theorem integral_norm_of_measure_le (ρ η : Measure K) {C : ℝ} (hC : 0 ≤ C)
    (hρ : ρ ≤ ENNReal.ofReal C • η) {h : K → ℝ} (hh : Integrable h η) :
    (∫ x, ‖h x‖ ∂ρ) ≤ C * ∫ x, ‖h x‖ ∂η := by
  have hl := integral_mono_measure hρ (Filter.Eventually.of_forall fun x => norm_nonneg (h x))
    (hh.norm.smul_measure ENNReal.ofReal_ne_top)
  simpa only [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul] using hl

variable (η : Measure K) [IsFiniteMeasure η] [η.Regular]
variable (Φ : (C(K,ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ)

theorem exists_integrable_bidual_readout :
    ∃ v : K → ℝ, Integrable v η ∧
      ∀ (ρ : Measure K) (_ : IsFiniteMeasure ρ), ρ ≤ η →
        Φ (Phi26.radonIntegralDual ρ) = ∫ x, v x ∂ρ := by
  obtain ⟨lam,hf,hr,hcap,hR⟩ := exists_dominated_riesz_measure η Φ
  let : IsFiniteMeasure lam := hf
  let : lam.Regular := hr
  let C : ℝ := ‖Φ‖
  have hC : 0 ≤ C := norm_nonneg _
  have hlac : lam ≪ η := (Measure.absolutelyContinuous_of_le hcap).trans
    Measure.smul_absolutelyContinuous
  let l (x : K) := (lam.rnDeriv η x).toReal
  have hlint : Integrable l η := by
    simpa [l] using Measure.integrableOn_toReal_rnDeriv
      (ν := η) (s := univ) (measure_ne_top lam univ)
  refine ⟨fun x => l x - C, hlint.sub (integrable_const C), ?_⟩
  intro ρ hfin hρ
  let : IsFiniteMeasure ρ := hfin
  have hρac := Measure.absolutelyContinuous_of_le hρ
  let a (x : K) := (ρ.rnDeriv η x).toReal
  have haint : Integrable a η := by
    simpa [a] using Measure.integrableOn_toReal_rnDeriv
      (ν := η) (s := univ) (measure_ne_top ρ univ)
  have hA := densityDual_rnDeriv η ρ hρac
  change densityDual η a haint = _ at hA
  have hRead : (∫ x, l x - C ∂ρ) = (∫ x, a x ∂lam) - C * ∫ x, a x ∂η := by
    rw [integral_sub (hlint.mono_measure hρ) (integrable_const _), integral_const]
    have hl1 : (∫ x, l x ∂ρ) = ∫ x, a x ∂lam := by
      rw [← integral_toReal_rnDeriv_mul hρac, ← integral_toReal_rnDeriv_mul hlac]
      exact integral_congr_ae (Filter.Eventually.of_forall (fun x => mul_comm (a x) (l x)))
    have h1 : (∫ x, a x ∂η) = ρ.real univ := by
      simpa [a, mul_one] using (integral_toReal_rnDeriv_mul (f := fun _ => (1:ℝ)) hρac)
    rw [hl1,h1,smul_eq_mul,mul_comm (ρ.real univ)]
  rw [hRead,← hA]
  let d := Φ (densityDual η a haint) - ((∫ x, a x ∂lam) - C * ∫ x, a x ∂η)
  suffices hz : |d| = 0 by
    have he : d = 0 := abs_eq_zero.mp hz
    unfold d at he
    linarith
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε he
  let δ := ε / (4*C+1)
  have hδ : 0 < δ := div_pos he (by positivity)
  have hδε : δ * (4*C+1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨f,hfδ,hfi⟩ := haint.exists_boundedContinuous_integral_sub_le hδ
  let g := f.toContinuousMap
  have hDiff : Φ (densityDual η a haint) - Φ (continuousWeightDual η g) =
      Φ (densityDual η (a-(g : K → ℝ)) (haint.sub hfi)) := by
    rw [← map_sub]
    exact congrArg Φ (densityDual_sub η a g haint hfi)
  have hOne : |Φ (densityDual η a haint) - Φ (continuousWeightDual η g)| ≤ C * δ := by
    rw [hDiff]
    refine (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((densityDual_norm_bound η (a-(g : K → ℝ)) (haint.sub hfi)).trans hfδ) hC)
  have hDiffInt : Integrable (a-(g : K → ℝ)) η := haint.sub hfi
  have hIntA : Integrable a lam :=
    (haint.smul_measure ENNReal.ofReal_ne_top).mono_measure hcap
  have hIntG : Integrable (fun x => g x) lam :=
    (hfi.smul_measure ENNReal.ofReal_ne_top).mono_measure hcap
  have hTwo : |(∫ x, a x ∂lam) - ∫ x, g x ∂lam| ≤ 2*C*δ := by
    rw [← integral_sub hIntA hIntG]
    exact (norm_integral_le_integral_norm _).trans <|
      (integral_norm_of_measure_le lam η (by positivity : 0 ≤ 2*C) hcap hDiffInt).trans
        (mul_le_mul_of_nonneg_left hfδ (by positivity))
  have hThree : |(∫ x, a x ∂η) - ∫ x, g x ∂η| ≤ δ := by
    rw [← integral_sub haint (show Integrable (fun x => g x) η from hfi)]
    exact (norm_integral_le_integral_norm _).trans hfδ
  have hfR := hR g
  change (∫ x, g x ∂lam) = Φ (continuousWeightDual η g) + C * ∫ x, g x ∂η at hfR
  have h3l := mul_le_mul_of_nonneg_left (abs_le.mp hThree).1 hC
  have h3u := mul_le_mul_of_nonneg_left (abs_le.mp hThree).2 hC
  have hlo := (abs_le.mp hOne).1
  have hhi := (abs_le.mp hOne).2
  have h2l := (abs_le.mp hTwo).1
  have h2u := (abs_le.mp hTwo).2
  exact abs_le.mpr ⟨by dsimp [d]; nlinarith [hδ.le], by dsimp [d]; nlinarith [hδ.le]⟩

end Phi27

namespace Phi27
open Set Filter MeasureTheory
open scoped Topology ENNReal
set_option maxSynthPendingDepth 5
variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
variable (η : Measure K) [IsFiniteMeasure η] [η.Regular]

theorem dominatedFiniteMeasure_weakContinuous :
    Continuous (fun ρ : {ρ : FiniteMeasure K // (ρ : Measure K) ≤ η} =>
      Phi26.radonBanachWeak ((ρ.1 : FiniteMeasure K) : Measure K)) := by
  apply WeakBilin.continuous_of_continuous_eval
  intro Φ
  obtain ⟨v,hv,hΦ⟩ := exists_integrable_bidual_readout η Φ
  change Continuous (fun ρ : {ρ : FiniteMeasure K // (ρ : Measure K) ≤ η} =>
    Φ (Phi26.radonIntegralDual (ρ.1 : Measure K)))

  have hEq : (fun ρ : {ρ : FiniteMeasure K // (ρ : Measure K) ≤ η} =>
    Φ (Phi26.radonIntegralDual (ρ.1 : Measure K))) =
    (fun ρ : {ρ : FiniteMeasure K // (ρ : Measure K) ≤ η} => ∫ x, v x ∂(ρ.1 : Measure K)) :=
    funext fun ρ => hΦ _ inferInstance ρ.2
  rw [hEq]
  apply continuous_of_uniform_approx_of_continuous
  intro U hU
  obtain ⟨ε,hε,hεU⟩ := Metric.uniformity_basis_dist.mem_iff.mp hU
  obtain ⟨f,hf,hfi⟩ := hv.exists_boundedContinuous_integral_sub_le (half_pos hε)
  refine ⟨fun ρ => ∫ x, f x ∂(ρ.1 : Measure K),
    (FiniteMeasure.continuous_integral_boundedContinuousFunction f).comp continuous_subtype_val,
    fun ρ => hεU ?_⟩
  change dist (∫ x, v x ∂(ρ.1 : Measure K)) (∫ x, f x ∂(ρ.1 : Measure K)) < ε
  rw [Real.dist_eq, ← integral_sub (hv.mono_measure ρ.2) (hfi.mono_measure ρ.2)]
  refine ((norm_integral_le_integral_norm (μ := (ρ.1 : Measure K)) (fun x => v x - f x)).trans ?_).trans_lt (half_lt_self hε)
  exact (integral_mono_measure ρ.2 (Filter.Eventually.of_forall (fun x => norm_nonneg (v x - f x)))
    (hv.sub hfi).norm).trans hf

end Phi27

namespace Phi27
open Set Filter MeasureTheory
open scoped Topology ENNReal
set_option maxSynthPendingDepth 5
variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]

omit [T2Space K] in
theorem narrow_clopenRestrict_continuous {C : Set K} (hC : IsClopen C) :
    Continuous (fun ρ : FiniteMeasure K => ρ.restrict C) := by
  apply FiniteMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro f
  let g : C(K,ℝ) := ⟨C.indicator f, hC.continuous_indicator f.continuous⟩
  have hEq : (fun ρ : FiniteMeasure K => ∫ x, f x ∂(ρ.restrict C : Measure K)) =
      (fun ρ : FiniteMeasure K => ∫ x, g x ∂(ρ : Measure K)) := by
    ext ρ
    exact (integral_indicator hC.isClosed.measurableSet).symm
  rw [hEq]
  exact FiniteMeasure.continuous_integral_continuousMap g

omit [T2Space K] in
theorem radonIntegralDual_norm_le (ρ : Measure K) [IsFiniteMeasure ρ] :
    ‖Phi26.radonIntegralDual ρ‖ ≤ ρ.real univ := by
  apply ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg
  intro g
  simpa [mul_comm, measureReal_def] using norm_integral_le_of_norm_le_const
    (μ := ρ) (C := ‖g‖) (Filter.Eventually.of_forall g.norm_coe_le_norm)

omit [T2Space K] in
theorem radonIntegralDual_sub_restrict (ρ : FiniteMeasure K) {C : Set K} (hC : MeasurableSet C) :
    Phi26.radonIntegralDual (ρ : Measure K) -
      Phi26.radonIntegralDual ((ρ.restrict C : FiniteMeasure K) : Measure K) =
      Phi26.radonIntegralDual ((ρ.restrict Cᶜ : FiniteMeasure K) : Measure K) := by
  ext f
  simp only [_root_.sub_apply, Phi26.radonIntegralDual_apply, FiniteMeasure.restrict_measure_eq]
  have hPlus := integral_add_measure
    (f.continuous.integrable_of_hasCompactSupport
      (μ := (ρ : Measure K).restrict C) (HasCompactSupport.of_compactSpace _))
    (f.continuous.integrable_of_hasCompactSupport
      (μ := (ρ : Measure K).restrict Cᶜ) (HasCompactSupport.of_compactSpace _))
  rw [Measure.restrict_add_restrict_compl hC] at hPlus
  linarith

theorem weakContinuous_of_controlled_clopenTruncations {T : Type*} [TopologicalSpace T]
    (ν : T → FiniteMeasure K) (hn : Continuous ν)
    (hCut : ∀ ε > (0 : ℝ), ∃ (C : Set K) (η : Measure K) (_ : IsFiniteMeasure η),
      IsClopen C ∧ η.Regular ∧ ∀ t, (ν t : Measure K).restrict C ≤ η ∧
        (ν t : Measure K).real Cᶜ ≤ ε) :
    Continuous (fun t => Phi26.radonBanachWeak (ν t : Measure K)) := by
  apply WeakBilin.continuous_of_continuous_eval
  intro Φ
  change Continuous (fun t => Φ (Phi26.radonIntegralDual (ν t : Measure K)))
  apply continuous_of_uniform_approx_of_continuous
  intro U hU
  obtain ⟨ε,hε,hεU⟩ := Metric.uniformity_basis_dist.mem_iff.mp hU
  let δ := ε / (‖Φ‖ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have heq : δ * (‖Φ‖+1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨C,η,hηf,hC,hηr,hsmall⟩ := hCut δ hδ
  let : IsFiniteMeasure η := hηf
  let : η.Regular := hηr
  let R (t : T) : {ρ : FiniteMeasure K // (ρ : Measure K) ≤ η} :=
    ⟨(ν t).restrict C, (hsmall t).1⟩
  have hR : Continuous R :=
    ((narrow_clopenRestrict_continuous hC).comp hn).subtype_mk _
  have hCont := (dominatedFiniteMeasure_weakContinuous η).comp hR
  refine ⟨fun t => Φ (Phi26.radonIntegralDual ((ν t).restrict C : Measure K)), ?_, fun t =>
    hεU ?_⟩
  · exact (WeakBilin.eval_continuous (topDualPairing ℝ _).flip Φ).comp hCont
  change dist (Φ (Phi26.radonIntegralDual (ν t : Measure K)))
    (Φ (Phi26.radonIntegralDual ((ν t).restrict C : Measure K))) < ε
  rw [Real.dist_eq, ← map_sub, radonIntegralDual_sub_restrict _ hC.isClosed.measurableSet]
  have hbound : ‖Phi26.radonIntegralDual ((ν t).restrict Cᶜ : Measure K)‖ ≤ δ := by
    apply (radonIntegralDual_norm_le _).trans
    simpa only [measureReal_def, FiniteMeasure.restrict_measure_eq, Measure.restrict_apply_univ] using
      (hsmall t).2
  have ht := (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hbound (norm_nonneg Φ))
  apply ht.trans_lt
  nlinarith

end Phi27

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Function Topology
open scoped Topology ENNReal
set_option maxSynthPendingDepth 5
set_option maxHeartbeats 700000
variable {K : Type*} [TopologicalSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

omit [BorelSpace K] in
theorem finiteRegular_le_of_clopen_basis (ρ eta : Measure K) [IsFiniteMeasure ρ]
    [IsFiniteMeasure eta] [ρ.Regular] [eta.Regular]
    (hB : IsTopologicalBasis {D : Set K | IsClopen D})
    (h : ∀ D : Set K, IsClopen D → ρ D ≤ eta D) :
    ρ ≤ eta := by
  apply Measure.le_iff.mpr
  intro U hU
  rw [hU.measure_eq_iSup_isCompact ρ]
  refine iSup_le fun C => iSup_le fun hCU => iSup_le fun hC => ?_
  have hle : ρ C ≤ eta C := by
    rw [compactRadon_measure_eq_clopen_outer ρ hC hB,compactRadon_measure_eq_clopen_outer eta hC hB]
    exact iInf_mono fun D => iInf_mono fun _ => h D D.isClopen
  exact hle.trans (measure_mono hCU)

variable {Ω : Type*}
local instance phase27StoneBorel (A : ConcreteSetAlgebra Ω) :
    MeasurableSpace (RawStoneSpace A) := borel _
local instance (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩

variable {A B : ConcreteSetAlgebra Ω} (c : FinitePositiveEventCharge A)
    (hAB : A.events ⊆ B.events)

def RawCellTracesAcross (D : B.Event) : Prop :=
  ∀ U : B.Event, ∃ (M Z : A.Event), c.value Z = 0 ∧
    ∀ x ∉ Z.1, (x ∈ D.1 ∩ U.1 ↔ x ∈ D.1 ∩ M.1)

theorem rawStoneCell_uniform_controller (D : B.Event) (hD : RawCellTracesAcross c D) :
    ∃ (eta : Measure (RawStoneSpace B)) (_ : IsFiniteMeasure eta), eta.Regular ∧
      ∀ ρ : CompactRadonFiniteMeasure (RawStoneSpace B),
        (ρ.1 : Measure (RawStoneSpace B)).map (rawStoneRestrict A hAB) =
          ((rawChargeRadon c).1 : Measure (RawStoneSpace A)) →
        (ρ.1 : Measure (RawStoneSpace B)).restrict (rawStoneHat B D) ≤ eta := by
  classical
  let p := rawStoneRestrict A hAB
  let μ : Measure (RawStoneSpace A) := (rawChargeRadon c).1
  let : IsFiniteMeasure μ := (rawChargeRadon c).1.2
  let : μ.Regular := (rawChargeRadon c).2
  let C := rawStoneHat B D
  have hC : IsClopen C := rawStoneHat_isClopen B D
  have hImg : MeasurableSet (p '' C) := (hC.isClosed.isCompact.image p.continuous).isClosed.measurableSet
  have hp := p.continuous.measurable
  obtain ⟨z,hzf,hzr,_,hzm,_,_⟩ := compactRadon_carrier_maximizing_extreme p
    (rawStoneRestrict_surjective A hAB) μ hC.isClosed.isCompact
  let : IsFiniteMeasure z := hzf
  let : z.Regular := hzr
  let eta := z.restrict C
  let : eta.Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top z C)
  refine ⟨eta,inferInstance,inferInstance, ?_⟩
  intro R hRm
  let ρ : Measure (RawStoneSpace B) := R.1
  let : IsFiniteMeasure ρ := R.1.2
  let : ρ.Regular := R.2
  let : (ρ.restrict C).Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top ρ C)
  apply finiteRegular_le_of_clopen_basis _ _ (rawStoneHat_basis_all_clopens B)
  intro V hV
  obtain ⟨U,rfl⟩ := rawStoneHat_surj_clopen B hV
  obtain ⟨M,Z,hZ,hTrace⟩ := hD U
  let M' := rawStoneHat B ⟨M.1,hAB M.2⟩
  let Z' := rawStoneHat B ⟨Z.1,hAB Z.2⟩
  have hM' : IsClopen M' := rawStoneHat_isClopen B _
  have hZ' : IsClopen Z' := rawStoneHat_isClopen B _
  have hMpre : p ⁻¹' rawStoneHat A M = M' := rawStoneRestrict_hat A hAB M
  have hZpre : p ⁻¹' rawStoneHat A Z = Z' := rawStoneRestrict_hat A hAB Z
  have hz0 : μ (rawStoneHat A Z) = 0 := (rawChargeRadon_hat c Z).trans hZ
  have hρz : ρ Z' = 0 := by
    rw [← hZpre, ← Measure.map_apply hp (rawStoneHat_isClopen A Z).isClosed.measurableSet]
    exact (congrArg (fun v : Measure (RawStoneSpace A) => v (rawStoneHat A Z)) hRm).trans hz0
  have hηz : eta Z' = 0 := by
    rw [← hZpre, ← Measure.map_apply hp (rawStoneHat_isClopen A Z).isClosed.measurableSet]
    change (z.restrict C).map p (rawStoneHat A Z) = 0
    rw [hzm]
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self (s := p '' C)) _ |>.trans_eq hz0)
  have hTraceStone : ((rawStoneHat B U ∩ C) \ Z') = ((M' ∩ C) \ Z') := by
    apply rawStone_clopen_eq_of_trace B ((hV.inter hC).diff hZ') ((hM'.inter hC).diff hZ')
    dsimp [C,M',Z']
    simp only [rawStoneHat_preimage]
    ext x
    exact ⟨fun h => ⟨((hTrace x h.2).mp h.1.symm).symm,h.2⟩,
      fun h => ⟨((hTrace x h.2).mpr h.1.symm).symm,h.2⟩⟩
  have hEquality (v : Measure (RawStoneSpace B)) (h0 : v Z' = 0) :
      v (rawStoneHat B U ∩ C) = v (M' ∩ C) := by
    rw [← measure_sdiff_null h0 (s := rawStoneHat B U ∩ C), hTraceStone,
      measure_sdiff_null h0]
  have hmeq : (ρ.restrict C) (rawStoneHat B U) = ρ (M' ∩ C) := by
    rw [Measure.restrict_apply hV.isClosed.measurableSet, hEquality ρ hρz]
  have hηeq : eta (rawStoneHat B U) = eta M' := by
    have help (V : Set (RawStoneSpace B)) (hvm : MeasurableSet V) :
        eta (V ∩ C) = eta V := by
      simp only [eta, Measure.restrict_apply hvm, Measure.restrict_apply
        (hvm.inter hC.isClosed.measurableSet), inter_assoc,inter_self]
    rw [← help (rawStoneHat B U) hV.isClosed.measurableSet, hEquality eta hηz,
      help M' hM'.isClosed.measurableSet]
  rw [hmeq,hηeq]
  have hsubset : M' ∩ C ⊆ p ⁻¹' (rawStoneHat A M ∩ p '' C) := by
    intro x hx
    exact ⟨(show x ∈ p ⁻¹' rawStoneHat A M from hMpre.symm ▸ hx.1),
      Set.mem_image_of_mem p hx.2⟩
  calc
    ρ (M' ∩ C) ≤ ρ (p ⁻¹' (rawStoneHat A M ∩ p '' C)) := measure_mono hsubset
    _ = μ (rawStoneHat A M ∩ p '' C) := by
      rw [← Measure.map_apply hp ((rawStoneHat_isClopen A M).isClosed.measurableSet.inter hImg)]
      exact congrArg (fun v : Measure (RawStoneSpace A) => v (rawStoneHat A M ∩ p '' C)) hRm
    _ = eta M' := by
      rw [← hMpre, ← Measure.map_apply hp (rawStoneHat_isClopen A M).isClosed.measurableSet]
      change _ = (z.restrict C).map p (rawStoneHat A M)
      rw [hzm,Measure.restrict_apply (rawStoneHat_isClopen A M).isClosed.measurableSet]

end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Function Filter Topology
open scoped Topology ENNReal
set_option maxSynthPendingDepth 5
set_option maxHeartbeats 850000
variable {Ω : Type*} {m n : MeasurableSpace Ω}
local instance phase27JoinStoneBorel (A : ConcreteSetAlgebra Ω) :
    MeasurableSpace (RawStoneSpace A) := borel _
local instance (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩

variable (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ]

theorem rawFiniteBlocks_banachWeakCompact (b : RawFiniteBlocks m n)
    (hTrace : ∀ (i : b.Index) (U : Set Ω), RawMS (m ⊔ n) U →
        ∃ (M Z : Set Ω), RawMS m M ∧ RawMS m Z ∧ μ Z = 0 ∧
          ∀ x ∉ Z, (x ∈ b.cell i ∩ U ↔ x ∈ b.cell i ∩ M)) :
    IsCompact
      (rawExtensionBanachWeakBody (rawBaseMeasureCharge μ) (B := rawSigmaAlgebra (m ⊔ n))
        (fun _ hZ => (le_sup_left : m ≤ m ⊔ n) _ hZ)) := by
  classical
  let r := m ⊔ n
  let A := rawSigmaAlgebra m
  let B := rawSigmaAlgebra r
  let hAB : A.events ⊆ B.events := fun _ hZ => (le_sup_left : m ≤ r) _ hZ
  let p := rawStoneRestrict A hAB
  let c : FinitePositiveEventCharge A := rawBaseMeasureCharge μ
  let μS : Measure (RawStoneSpace A) := (rawChargeRadon c).1
  let : IsFiniteMeasure μS := (rawChargeRadon c).1.2
  let : μS.Regular := (rawChargeRadon c).2
  let D (i : b.Index) : B.Event := ⟨b.cell i,b.cell_measurable i⟩
  let C (i : b.Index) := rawStoneHat B (D i)
  let W (j : ℕ) : A.Event := ⟨b.base j,b.base_measurable j⟩
  let W' (j : ℕ) : B.Event := ⟨(W j).1,hAB (W j).2⟩
  have hCl (i) : IsClopen (C i) := rawStoneHat_isClopen B (D i)
  have hCd : Pairwise (Disjoint on C) := by
    intro i j hij
    have hinc : (D i).1 ⊆ (D j).1ᶜ := fun x hx hy => Set.disjoint_left.mp (b.cell_disjoint hij) hx hy
    have he := (rawStoneHat_order_iff B (D i) ⟨(D j).1ᶜ,B.compl_mem (D j).2⟩).mpr hinc
    rw [rawStoneHat_compl] at he
    exact Set.disjoint_left.mpr (fun x hx => he hx)
  have hTr (i) : RawCellTracesAcross c (D i) := by
    intro U
    obtain ⟨M,Z,hM,hZ,h0,hT⟩ := hTrace i U.1 U.2
    exact ⟨⟨M,hM⟩,⟨Z,hZ⟩,h0,hT⟩
  choose E hEFin hEReg hED using fun i => rawStoneCell_uniform_controller c hAB (D i) (hTr i)
  let (i : b.Index) : IsFiniteMeasure (E i) := hEFin i
  let (i : b.Index) : (E i).Regular := hEReg i
  let J (N : ℕ) : Finset b.Index := (Finset.range N).sigma (fun j => Finset.univ)
  let P (N : ℕ) : A.Event :=
    ⟨⋃ j ∈ Finset.range N, (W j).1, A.biUnion_mem (Finset.range N) W⟩
  let F (N : ℕ) := ⋃ i ∈ J N, C i
  have hPart (j : ℕ) : (⋃ k : Fin (b.width j), C ⟨j,k⟩) = rawStoneHat B (W' j) := by
    let a (k : Fin (b.width j)) := D ⟨j,k⟩
    change (⋃ k, rawStoneHat B (a k)) = _
    have he := rawStoneHat_biUnion B (Finset.univ : Finset (Fin (b.width j))) a
    rw [show (⟨⋃ k ∈ (Finset.univ : Finset (Fin (b.width j))), (a k).1,
       B.biUnion_mem Finset.univ a⟩ : B.Event) = W' j from
       Subtype.ext (by simpa only [Finset.mem_univ, iUnion_true] using b.block_cover j)] at he
    simpa only [Finset.mem_univ,iUnion_true] using he.symm
  have hF (N) : F N = p ⁻¹' rawStoneHat A (P N) := by
    rw [rawStoneRestrict_hat]
    have hx : (⟨(P N).1,hAB (P N).2⟩ : B.Event) =
        ⟨⋃ j ∈ Finset.range N, (W' j).1,B.biUnion_mem (Finset.range N) W'⟩ := rfl
    rw [hx,rawStoneHat_biUnion]
    simp_rw [← hPart]
    ext x
    simp only [F, mem_iUnion, J, Finset.mem_sigma, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨j,k⟩,hj,hx⟩
      exact ⟨j,hj,k,hx⟩
    · rintro ⟨j,hj,k,hx⟩
      exact ⟨⟨j,k⟩,hj,hx⟩
  have hFcl (N) : IsClopen (F N) := by
    rw [hF]
    exact (rawStoneHat_isClopen A _).preimage p.continuous
  let T (N : ℕ) : Set Ω := (P N).1ᶜ
  have hTmeas (N : ℕ) : RawMS m (T N) := (P N).2.compl
  have hTanti : Antitone T := by
    intro i j hij x hx hxi
    obtain ⟨k,hk,hkx⟩ := mem_iUnion₂.mp hxi
    exact hx (mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hij),hkx⟩)
  have hT0 : (⋂ N, T N) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x h
    have hAll : x ∈ ⋃ j, b.base j := by simp [b.base_cover]
    obtain ⟨j,hj⟩ := mem_iUnion.mp hAll
    exact mem_iInter.mp h (j+1) (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self _),hj⟩)
  have ht0 := @tendsto_measure_iInter_atTop Ω ℕ m μ T _ _
    (fun j => (hTmeas j).nullMeasurableSet) hTanti ⟨0,measure_ne_top _ _⟩
  rw [hT0,measure_empty] at ht0
  have ht : Tendsto (fun N => μ.real (T N)) atTop (𝓝 0) := by
    simpa [measureReal_def, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht0
  let Q := compactRadonLiftSet p μS
  have hQ : IsCompact Q := compactRadonLiftSet_isCompact p μS
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let ν (ρ : Q) : FiniteMeasure (RawStoneSpace B) := ρ.1.1
  have hn : Continuous ν := continuous_subtype_val.comp continuous_subtype_val
  have hCuts : ∀ ε > (0 : ℝ), ∃ (C' : Set (RawStoneSpace B)) (η : Measure (RawStoneSpace B))
      (_ : IsFiniteMeasure η), IsClopen C' ∧ η.Regular ∧ ∀ t : Q,
        (ν t : Measure (RawStoneSpace B)).restrict C' ≤ η ∧ (ν t : Measure (RawStoneSpace B)).real C'ᶜ ≤ ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := ((tendsto_order.mp ht).2 ε hε).exists
    let η : Measure (RawStoneSpace B) := ∑ i ∈ J N, E i
    let : IsFiniteMeasure η := by dsimp [η]; infer_instance
    let : η.Regular := regular_of_finite_innerRegular _
    refine ⟨F N,η,inferInstance,hFcl N,inferInstance,fun ρ => ?_⟩
    have hMarg : (ν ρ : Measure (RawStoneSpace B)).map p = μS := ρ.2
    have hDom : (ν ρ : Measure (RawStoneSpace B)).restrict (F N) ≤ η := by
      have hm : ∀ i, MeasurableSet (C i) := fun i => (hCl i).isClosed.measurableSet
      rw [show (ν ρ : Measure (RawStoneSpace B)).restrict (F N) =
        Measure.sum (fun i : (J N) => (ν ρ : Measure (RawStoneSpace B)).restrict (C i.1)) from
        Measure.restrict_biUnion_finset (fun _ _ _ _ hne => hCd hne) hm]
      rw [Measure.sum_fintype]
      dsimp only [η]
      rw [← Finset.sum_coe_sort (J N) E]
      exact Finset.sum_le_sum fun (i : ↥(J N)) _ => hED i.1 ρ.1 hMarg
    refine ⟨hDom,?_⟩
    have hTail (V : A.Event) : (ν ρ : Measure (RawStoneSpace B))
        (p ⁻¹' rawStoneHat A V) = c.value V := by
      rw [← Measure.map_apply p.continuous.measurable (rawStoneHat_isClopen A V).isClosed.measurableSet,hMarg]
      exact rawChargeRadon_hat c V
    rw [measureReal_def,hF,← preimage_compl, ← rawStoneHat_compl, hTail]
    exact hN.le
  have hcont : Continuous (fun ρ : Q => Phi26.radonBanachWeak (ν ρ : Measure (RawStoneSpace B))) :=
    Phi27.weakContinuous_of_controlled_clopenTruncations ν hn hCuts
  have him := isCompact_range hcont
  change IsCompact (rawExtensionBanachWeakBody c hAB)
  convert him using 1
  ext v
  constructor
  · rintro ⟨d,rfl⟩
    have hd := (rawChargeRadon_map_iff c hAB d.1).mpr d.2
    exact ⟨⟨rawChargeRadon d.1,hd⟩,rfl⟩
  · rintro ⟨ρ,rfl⟩
    have hr : RawChargeExtends c hAB (radonRawCharge ρ.1) := by
      apply (rawChargeRadon_map_iff c hAB _).mp
      rw [rawChargeRadon_of_radonRawCharge]
      exact ρ.2
    refine ⟨⟨radonRawCharge ρ.1,hr⟩,?_⟩
    change Phi26.radonBanachWeak ((rawChargeRadon (radonRawCharge ρ.1)).1 : Measure (RawStoneSpace B)) =
      Phi26.radonBanachWeak (ρ.1.1 : Measure (RawStoneSpace B))
    rw [rawChargeRadon_of_radonRawCharge]

theorem rawSigmaJoin_banachWeakCompact_of_outer_exhaustive
    (h : RawOuterExhaustive (m := m) μ n) :
    IsCompact (rawExtensionBanachWeakBody (rawBaseMeasureCharge μ)
      (B := rawSigmaAlgebra (m ⊔ n)) (fun _ hZ => (le_sup_left : m ≤ m ⊔ n) _ hZ)) := by
  obtain ⟨b,hb,_,_⟩ := rawSigmaJoin_of_outer_exhaustive μ h
  exact rawFiniteBlocks_banachWeakCompact μ b hb

theorem rawSigmaJoin_outer_exhaustive_iff_banachWeakCompact :
    RawOuterExhaustive (m := m) μ n ↔
    IsCompact (rawExtensionBanachWeakBody (rawBaseMeasureCharge μ)
      (B := rawSigmaAlgebra (m ⊔ n)) (fun _ hZ => (le_sup_left : m ≤ m ⊔ n) _ hZ)) :=
  ⟨rawSigmaJoin_banachWeakCompact_of_outer_exhaustive μ,
    rawSigmaJoin_outer_exhaustive_of_banachWeakCompact μ⟩


theorem rawSigmaJoin_allCA_iff_banachWeakCompact :
    (∀ d : FinitePositiveEventCharge (rawSigmaAlgebra (m ⊔ n)),
      (∀ Z (hZ : RawMS m Z), rawSigmaValue d Z ((le_sup_left : m ≤ m ⊔ n) _ hZ) = μ Z) →
        @RawChargeCountablyAdditive Ω (m ⊔ n) d) ↔
    IsCompact (rawExtensionBanachWeakBody (rawBaseMeasureCharge μ)
      (B := rawSigmaAlgebra (m ⊔ n)) (fun _ hZ => (le_sup_left : m ≤ m ⊔ n) _ hZ)) :=
  ((rawSigmaJoin_outer_exhaustive_iff_allCA (m := m) (n := n) μ).symm).trans
    (rawSigmaJoin_outer_exhaustive_iff_banachWeakCompact μ)

#print axioms rawSigmaJoin_allCA_iff_banachWeakCompact
#print axioms Phi27.exists_integrable_bidual_readout
#print axioms Phi27.dominatedFiniteMeasure_weakContinuous
#print axioms rawStoneCell_uniform_controller
#print axioms rawFiniteBlocks_banachWeakCompact
#print axioms rawSigmaJoin_outer_exhaustive_iff_banachWeakCompact

end InvariantsAndUniversality.MeasureGeometry


end
