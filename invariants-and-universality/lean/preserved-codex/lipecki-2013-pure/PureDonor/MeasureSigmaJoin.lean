module

public import MeasureGeometry
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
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
end RelativeInfiniteRank
end InvariantsAndUniversality.MeasureGeometry
