module

public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fin.Tuple.Basic
public import OptimalDomination
import all OptimalDomination
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Floor.Semiring

public section
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
variable {X : Type*} [MeasurableSpace X]

/-- Atomlessness in the measure algebra, not absence of point masses.
This form does not require any standard-Borel realization. -/
def EventAtomlessOn (μ : Measure X) (E : Set X) : Prop :=
  ∀ A ⊆ E, MeasurableSet A → 0 < μ A →
    ∃ B ⊆ A, MeasurableSet B ∧ 0 < μ B ∧ 0 < μ (A \ B)

theorem EventAtomlessOn.mono {μ : Measure X} {A E : Set X} (h : EventAtomlessOn μ E)
    (hA : A ⊆ E) : EventAtomlessOn μ A :=
  fun B hB => h B (hB.trans hA)

/-- Arbitrarily small genuinely positive measurable cut. -/
theorem EventAtomlessOn.small_positive {μ : Measure X} [IsFiniteMeasure μ]
    {E : Set X} (h : EventAtomlessOn μ E) (hE : MeasurableSet E) (hpos : 0 < μ E)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A ⊆ E, MeasurableSet A ∧ 0 < μ A ∧ μ A < ε := by
  let Q := {A : Set X // A ⊆ E ∧ MeasurableSet A ∧ 0 < μ A}
  let d := ⨅ A : Q, μ A.1
  let hE' : Q := ⟨E,Subset.rfl,hE,hpos⟩
  have hd : d = 0 := by
    by_contra hn
    have df := ne_top_of_le_ne_top (measure_ne_top μ E) (show d ≤ μ E from iInf_le (fun A : Q => μ A.1) hE')
    have ht : d < d + d := ENNReal.lt_add_right df hn
    obtain ⟨A,hA⟩ := iInf_lt_iff.mp ht
    obtain ⟨B,hBA,hBm,hBp,hAp⟩ := h A.1 A.2.1 A.2.2.1 A.2.2.2
    let b : Q := ⟨B,hBA.trans A.2.1,hBm,hBp⟩
    let c : Q := ⟨A.1 \ B,sdiff_subset.trans A.2.1,A.2.2.1.diff hBm,hAp⟩
    have hz := measure_sdiff_add_inter (μ := μ) A.1 hBm
    rw [inter_eq_right.mpr hBA] at hz
    exact (not_le_of_gt hA) ((add_le_add (iInf_le _ c) (iInf_le _ b)).trans_eq hz)
  have he : d < ε := hd ▸ hε
  obtain ⟨A,hA⟩ := iInf_lt_iff.mp he
  exact ⟨A.1,A.2.1,A.2.2.1,A.2.2.2,hA⟩

/-- In an arbitrary measurable space, take an actual cut of any
prescribed mass in a diffuse finite measure-algebra event. -/
theorem EventAtomlessOn.exact_split {μ : Measure X} [IsFiniteMeasure μ]
    {E : Set X} (h : EventAtomlessOn μ E) (hE : MeasurableSet E)
    {t : ℝ≥0∞} (ht : t ≤ μ E) : ∃ A ⊆ E, MeasurableSet A ∧ μ A = t := by
  classical
  let W := {A : Set X // A ⊆ E ∧ MeasurableSet A ∧ μ A ≤ t}
  let N (a : W) := {b : W // a.1 ⊆ b.1}
  let gain (a : W) := ⨆ b : N a, μ (b.1.1 \ a.1)
  have hg (a : W) : gain a ≤ μ E := iSup_le fun b => measure_mono (sdiff_subset.trans b.1.2.1)
  have ex (a : W) : ∃ b : N a, gain a / 2 ≤ μ (b.1.1 \ a.1) := by
    by_cases hz : gain a = 0
    · exact ⟨⟨a,Subset.rfl⟩,by simp [hz]⟩
    · obtain ⟨b,hb⟩ := lt_iSup_iff.mp (ENNReal.half_lt_self hz
        (ne_top_of_le_ne_top (measure_ne_top μ E) (hg a)))
      exact ⟨b,hb.le⟩
  let step (a : W) : N a := Classical.choose (ex a)
  let a (n : ℕ) : W := Nat.rec ⟨∅,empty_subset E,MeasurableSet.empty,by simp⟩
    (fun _ b => (step b).1) n
  have hmono : Monotone (fun n => (a n).1) := monotone_nat_of_le_succ fun n => (step (a n)).2
  let A := ⋃ n, (a n).1
  have hAm : MeasurableSet A := MeasurableSet.iUnion fun n => (a n).2.2.1
  have hAs : A ⊆ E := iUnion_subset fun n => (a n).2.1
  have huu : μ A = ⨆ n, μ (a n).1 := hmono.measure_iUnion
  have hAl : μ A ≤ t := huu.trans_le (iSup_le fun n => (a n).2.2.2)
  refine ⟨A,hAs,hAm,le_antisymm hAl ?_⟩
  by_contra hn
  have hlt : μ A < t := lt_of_not_ge hn
  have hR : 0 < μ (E \ A) := by
    rw [measure_sdiff hAs hAm.nullMeasurableSet (measure_ne_top _ _)]
    exact tsub_pos_iff_lt.mpr (hlt.trans_le ht)
  obtain ⟨B,hB,hBm,hBp,hBlt⟩ :=
    (h.mono (sdiff_subset : E \ A ⊆ E)).small_positive (hE.diff hAm) hR (tsub_pos_iff_lt.mpr hlt)
  have hAB : Disjoint A B := disjoint_left.mpr (fun x hx hbx => (hB hbx).2 hx)
  have hBA (n : ℕ) : Disjoint (a n).1 B :=
    hAB.mono_left (subset_iUnion (fun n => (a n).1) n)
  have hUBs (n : ℕ) : (a n).1 ∪ B ⊆ E := union_subset (a n).2.1 (hB.trans sdiff_subset)
  have hUBt (n : ℕ) : μ ((a n).1 ∪ B) ≤ t := by
    rw [measure_union (hBA n) hBm]
    have he := (ENNReal.le_sub_iff_add_le_left (measure_ne_top μ A) hAl).mp hBlt.le
    exact (add_le_add ((measure_mono (subset_iUnion (fun n => (a n).1) n))) le_rfl).trans he
  have hgain (n : ℕ) : μ B ≤ gain (a n) := by
    let b : N (a n) := ⟨⟨(a n).1 ∪ B,hUBs n,(a n).2.2.1.union hBm,hUBt n⟩,subset_union_left⟩
    have he : b.1.1 \ (a n).1 = B := by
      ext x
      change (x ∈ (a n).1 ∨ x ∈ B) ∧ x ∉ (a n).1 ↔ x ∈ B
      exact ⟨fun q => q.1.resolve_left q.2,fun q => ⟨Or.inr q,fun hc => disjoint_left.mp (hBA n) hc q⟩⟩
    rw [← he]
    exact le_iSup (fun b : N (a n) => μ (b.1.1 \ (a n).1)) b
  have hstep (n : ℕ) : μ (a n).1 + μ B / 2 ≤ μ (a (n+1)).1 := by
    have hq := Classical.choose_spec (ex (a n))
    have hd : μ ((a (n+1)).1 \ (a n).1) + μ (a n).1 = μ (a (n+1)).1 := by
      simpa only [inter_eq_right.mpr (hmono (Nat.le_succ n))] using
        measure_sdiff_add_inter (μ := μ) (a (n+1)).1 (a n).2.2.1
    rw [← hd,add_comm (μ (a n).1)]
    exact add_le_add ((ENNReal.div_le_div_right (hgain n) 2).trans hq) le_rfl
  have hbad : μ A + μ B / 2 ≤ μ A := by
    nth_rw 1 [huu]
    rw [ENNReal.iSup_add]
    exact iSup_le fun n => (hstep n).trans (measure_mono (subset_iUnion (fun n => (a n).1) (n+1)))
  exact (not_le_of_gt (ENNReal.lt_add_right (measure_ne_top μ A)
    ((ENNReal.div_pos hBp.ne' (by simp)).ne'))) hbad

/-- Prescribed masses on a finite nonempty list are realized by a partition
of the actual event, including pieces of mass zero and empty pieces. -/
theorem EventAtomlessOn.finite_partition {μ : Measure X} [IsFiniteMeasure μ]
    {E : Set X} (h : EventAtomlessOn μ E) (hE : MeasurableSet E)
    (n : ℕ) (b : Fin (n+1) → ℝ≥0∞) (hb : ∑ i, b i = μ E) :
    ∃ A : Fin (n+1) → Set X, (∀ i, MeasurableSet (A i)) ∧
      Pairwise (Function.onFun Disjoint A) ∧ (⋃ i, A i) = E ∧ ∀ i, μ (A i) = b i := by
  induction n generalizing E with
  | zero =>
    change Fin 1 → ℝ≥0∞ at b
    refine ⟨fun _ : Fin 1 => E,fun _ => hE,fun i j hij => (hij ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim,?_,?_⟩
    · ext x
      exact ⟨fun hx => (mem_iUnion.mp hx).choose_spec,fun hx => mem_iUnion.mpr ⟨0,hx⟩⟩
    · intro i
      rw [Fin.eq_zero i]
      exact hb.symm.trans (Fin.sum_univ_one b)
  | succ n ih =>
    have h0 : b 0 ≤ μ E := (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ _)).trans_eq hb
    obtain ⟨D,hD,hDm,hDm'⟩ := h.exact_split hE h0
    have hr : ∑ i : Fin (n+1), b i.succ = μ (E \ D) := by
      have hs := (Fin.sum_univ_succ b).symm.trans hb
      rw [measure_sdiff hD hDm.nullMeasurableSet (measure_ne_top _ _),← hs,← hDm',
        ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
    obtain ⟨C,hCm,hCd,hCu,hC⟩ := ih (h.mono sdiff_subset) (hE.diff hDm) (fun i => b i.succ) hr
    let A : Fin (n+2) → Set X := Fin.cases D C
    have hCr (i : Fin (n+1)) : C i ⊆ E \ D := hCu ▸ subset_iUnion C i
    have disj (i : Fin (n+1)) : Disjoint D (C i) := by
      exact disjoint_left.mpr fun x hxd hxc => (hCr i hxc).2 hxd
    refine ⟨A,Fin.cases hDm hCm,?_,?_,Fin.cases hDm' hC⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · intro hn
          exact (hn rfl).elim
        · intro _
          exact disj j
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · intro _
          exact (disj i).symm
        · intro hn
          exact hCd (fun he => hn (congrArg Fin.succ he))
    · ext x
      rw [mem_iUnion]
      constructor
      · rintro ⟨i,hi⟩
        exact Fin.cases (fun hx => hD hx) (fun i hx => (hCr i hx).1) i hi
      · intro hx
        by_cases hxD : x ∈ D
        · exact ⟨0,hxD⟩
        · have ht : x ∈ ⋃ i, C i := hCu.symm ▸ show x ∈ E \ D from ⟨hx,hxD⟩
          obtain ⟨i,hi⟩ := mem_iUnion.mp ht
          exact ⟨i.succ,hi⟩

#print axioms EventAtomlessOn.small_positive
#print axioms EventAtomlessOn.exact_split
#print axioms EventAtomlessOn.finite_partition

end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
variable {X : Type*} [MeasurableSpace X]

/-- A positive atom of the measure algebra, represented by a raw measurable event. -/
def PositiveMeasureAtom (μ : Measure X) (A : Set X) : Prop :=
  MeasurableSet A ∧ 0 < μ A ∧
    ∀ B ⊆ A, MeasurableSet B → 0 < μ B → μ (A \ B) = 0

theorem measurable_atom_or_diffuse {μ : Measure X} {E : Set X} :
    EventAtomlessOn μ E ↔ ∀ A ⊆ E, ¬ PositiveMeasureAtom μ A := by
  classical
  constructor
  · intro h A hA hat
    obtain ⟨B,hB,hBm,hBp,hBad⟩ := h A hA hat.1 hat.2.1
    exact hBad.ne' (hat.2.2 B hB hBm hBp)
  · intro h A hA hAm hAp
    by_contra hn
    apply h A hA
    refine ⟨hAm,hAp,fun B hB hBm hBp => ?_⟩
    exact nonpos_iff_eq_zero.mp (not_lt.mp (fun hp => hn ⟨B,hB,hBm,hBp,hp⟩))

/-- Choose every positive measure atom up to the residual diffuse piece.
The selected representatives are literally disjoint, not merely mod null. -/
theorem atomless_remaining_after_atoms (μ : Measure X) [IsFiniteMeasure μ]
    {E : Set X} (hE : MeasurableSet E) :
    ∃ A : ℕ → Set X, (∀ j, A j ⊆ E) ∧ (∀ j, MeasurableSet (A j)) ∧
      Pairwise (Function.onFun Disjoint A) ∧ (∀ j, A j = ∅ ∨ PositiveMeasureAtom μ (A j)) ∧
      EventAtomlessOn μ (E \ ⋃ j, A j) := by
  classical
  let V := {B : Set X // MeasurableSet B}
  let Offer (B : V) := {A : Set X // A ⊆ B.1 ∧ (A = ∅ ∨ PositiveMeasureAtom μ A)}
  let cap (B : V) := ⨆ A : Offer B, μ A.1
  have cfin (B : V) : cap B ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top μ B.1)
      (iSup_le fun (A : Offer B) => measure_mono A.2.1)
  have chooseOffer (B : V) : ∃ A : Offer B, cap B / 2 ≤ μ A.1 := by
    by_cases h : cap B = 0
    · exact ⟨⟨∅,empty_subset _,Or.inl rfl⟩,by simp [h]⟩
    · obtain ⟨A,hA⟩ := lt_iSup_iff.mp (ENNReal.half_lt_self h (cfin B))
      exact ⟨A,hA.le⟩
  let s (B : V) := Classical.choose (chooseOffer B)
  have sm (B : V) : MeasurableSet (s B).1 := (s B).2.2.elim
    (fun h => by rw [h]; exact MeasurableSet.empty) (fun h => h.1)
  let step (B : V) : V := ⟨B.1 \ (s B).1,B.2.diff (sm B)⟩
  let R (j : ℕ) : V := Nat.rec ⟨E,hE⟩ (fun _ => step) j
  let A (j : ℕ) := (s (R j)).1
  have hA (j : ℕ) : A j ⊆ (R j).1 := (s (R j)).2.1
  have hr : Antitone (fun j => (R j).1) := antitone_nat_of_succ_le fun _ => sdiff_subset
  have hs (i j : ℕ) (hij : i < j) : Disjoint (A i) (A j) := by
    refine disjoint_left.mpr fun x hx h'x => ?_
    have he := hr (Nat.succ_le_of_lt hij) (hA j h'x)
    exact he.2 hx
  have hDis : Pairwise (Function.onFun Disjoint A) := fun i j hij =>
    (lt_or_gt_of_ne hij).elim (hs i j) (fun hj => (hs j i hj).symm)
  have hAs (j : ℕ) : A j ⊆ E := (hA j).trans (hr (Nat.zero_le j))
  refine ⟨A,hAs,fun j => sm (R j),hDis,fun j => (s (R j)).2.2,?_⟩
  rw [measurable_atom_or_diffuse]
  intro B hB hAt
  have allRem (j : ℕ) : B ⊆ (R j).1 := by
    induction j with
    | zero => exact hB.trans sdiff_subset
    | succ j ih =>
      intro x hx
      exact ⟨ih hx,fun h => (hB hx).2 (mem_iUnion.mpr ⟨j,h⟩)⟩
  have lower (j : ℕ) : μ B / 2 ≤ μ (A j) := by
    let b : Offer (R j) := ⟨B,allRem j,Or.inr hAt⟩
    exact (ENNReal.div_le_div_right (le_iSup (fun a : Offer (R j) => μ a.1) b) 2).trans
      (Classical.choose_spec (chooseOffer (R j)))
  have hMass : ∞ ≤ μ (⋃ j, A j) := by
    rw [measure_iUnion hDis (fun j => sm (R j))]
    have hhalf : μ B / 2 ≠ 0 := (ENNReal.div_pos hAt.2.1.ne' (b := 2) (by simp)).ne'
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hhalf]
    exact ENNReal.tsum_le_tsum lower
  exact measure_ne_top μ _ (top_le_iff.mp hMass)

theorem PositiveMeasureAtom.ac_scalar {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A : Set X} (hA : PositiveMeasureAtom μ A) (hν : ν ≪ μ.restrict A) :
    ν = (ν univ / μ A) • μ.restrict A := by
  ext1 E hE
  have ht (B : Set X) (hB : MeasurableSet B) : (μ.restrict A) B = μ (B ∩ A) :=
    Measure.restrict_apply hB
  by_cases hzero : μ (E ∩ A) = 0
  · rw [hν (by rwa [ht E hE]),Measure.smul_apply,ht E hE,hzero,smul_zero]
  · have hRem : μ (A \ (E ∩ A)) = 0 :=
      hA.2.2 (E ∩ A) inter_subset_right (hE.inter hA.1) (bot_lt_iff_ne_bot.mpr hzero)
    have he : Eᶜ ∩ A = A \ (E ∩ A) := by ext x; simp only [mem_inter_iff,mem_compl_iff,Set.mem_sdiff]; tauto
    have hzero' : (μ.restrict A) Eᶜ = 0 := by rw [ht _ hE.compl,he,hRem]
    have hEq : ν E = ν univ := by
      simpa [hν hzero'] using measure_add_measure_compl (μ := ν) hE
    have hEq' : (μ.restrict A) E = μ A := by
      simpa [hzero'] using measure_add_measure_compl (μ := μ.restrict A) hE
    rw [hEq,Measure.smul_apply,hEq',smul_eq_mul,ENNReal.div_mul_cancel hA.2.1.ne' (measure_ne_top _ _)]

#print axioms atomless_remaining_after_atoms
#print axioms PositiveMeasureAtom.ac_scalar
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X]
set_option linter.unusedSectionVars false

structure MeasureCellPartition (E : Set X) (I : Type*) where
  cells : I → Set X
  measurable : ∀ i, MeasurableSet (cells i)
  disjoint : Pairwise (Function.onFun Disjoint cells)
  cover : (⋃ i, cells i) = E

theorem MeasureCellPartition.sub {E : Set X} {I : Type*} (A : MeasureCellPartition E I)
    (i : I) : A.cells i ⊆ E := by
  have h := subset_iUnion A.cells i
  rwa [A.cover] at h

theorem EventAtomlessOn.indexed_partition {μ : Measure X} [IsFiniteMeasure μ]
    {E : Set X} (h : EventAtomlessOn μ E) (hE : MeasurableSet E) (I : Type*) [Fintype I] [Nonempty I]
    (b : I → ℝ≥0∞) (hb : ∑ i, b i = μ E) :
    ∃ A : MeasureCellPartition E I, ∀ i, μ (A.cells i) = b i := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let e : I ≃ Fin (n+1) := (Fintype.equivFin I).trans (finCongr hn)
  obtain ⟨A,hm,hd,hc,hMass⟩ := h.finite_partition hE n (b ∘ e.symm)
    (((Equiv.sum_comp e.symm b).trans hb))
  refine ⟨⟨A ∘ e,fun i => hm (e i),fun i j h => hd (fun h' => h (e.injective h')),?_⟩,
    fun i => by simp [hMass]⟩
  rw [← hc]
  ext x
  simp only [mem_iUnion,Function.comp_apply]
  exact ⟨fun ⟨i,hi⟩ => ⟨e i,hi⟩,fun ⟨i,hi⟩ => ⟨e.symm i,by simpa using hi⟩⟩

theorem EventAtomlessOn.equal_partition {μ : Measure X} [IsFiniteMeasure μ]
    {E : Set X} (h : EventAtomlessOn μ E) (hE : MeasurableSet E) (I : Type*) [Fintype I] [Nonempty I] :
    ∃ A : MeasureCellPartition E I, ∀ i, μ (A.cells i) = μ E / (Fintype.card I : ℝ≥0∞) := by
  have hcard : (Fintype.card I : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := I)
  apply h.indexed_partition hE I
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact ENNReal.mul_div_cancel hcard (by simp)

universe u
@[expose] def WordCells (I : Type u) : ℕ → Type u := Nat.rec PUnit.{u+1} (fun _ T => T × I)

instance wordCells_fintype (I : Type*) [Fintype I] (n : ℕ) : Fintype (WordCells I n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n inst => exact inferInstanceAs (Fintype (WordCells I n × I))

def MeasureCellPartition.extendSplit {E : Set X} {I J : Type*}
    (A : MeasureCellPartition E I) (B : ∀ i, MeasureCellPartition (A.cells i) J) :
    MeasureCellPartition E (I × J) where
  cells ij := (B ij.1).cells ij.2
  measurable ij := (B ij.1).measurable ij.2
  disjoint := by
    intro i j hij
    by_cases h : i.1 = j.1
    · obtain ⟨i₁,i₂⟩ := i
      obtain ⟨j₁,j₂⟩ := j
      change i₁ = j₁ at h
      subst j₁
      exact (B i₁).disjoint (fun hh => hij (Prod.ext rfl hh))
    · exact (A.disjoint h).mono ((B _).sub _) ((B _).sub _)
  cover := by
    refine Eq.trans ?_ A.cover
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨⟨i,j⟩,hx⟩
      exact ⟨i,(B i).sub j hx⟩
    · rintro ⟨i,hx⟩
      have h₂ : x ∈ ⋃ j, (B i).cells j := by rwa [(B i).cover]
      obtain ⟨j,hj⟩ := mem_iUnion.mp h₂
      exact ⟨⟨i,j⟩,hj⟩

structure UniformWordTree (μ : Measure X) (E : Set X) (I : Type*) [Fintype I] where
  partition : ∀ n, MeasureCellPartition E (WordCells I n)
  parent : ∀ (n : ℕ) (w : WordCells I n), (⋃ i : I, (partition (n+1)).cells (w,i)) =
    (partition n).cells w
  masses : ∀ (n : ℕ) (w : WordCells I n) (i : I), μ ((partition (n+1)).cells (w,i)) =
    μ ((partition n).cells w) / (Fintype.card I : ℝ≥0∞)

theorem EventAtomlessOn.uniform_word_tree {μ : Measure X} [IsFiniteMeasure μ]
    {E : Set X} (h : EventAtomlessOn μ E) (hE : MeasurableSet E) (I : Type*) [Fintype I] [Nonempty I] :
    Nonempty (UniformWordTree μ E I) := by
  classical
  let split {F : Set X} (hF : F ⊆ E) (hFm : MeasurableSet F) :=
    Classical.choose ((h.mono hF).equal_partition hFm I)
  let first : MeasureCellPartition E (WordCells I 0) := ⟨fun _ => E,fun _ => hE,
    fun i j he => (he ((by cases i; cases j; rfl))).elim,
    by ext x; exact ⟨fun hx => (mem_iUnion.mp hx).choose_spec,fun hx => mem_iUnion.mpr ⟨PUnit.unit,hx⟩⟩⟩
  let next (n : ℕ) (A : MeasureCellPartition E (WordCells I n)) :
      MeasureCellPartition E (WordCells I (n+1)) :=
    A.extendSplit (fun w => split (A.sub w) (A.measurable w))
  let A : ∀ n, MeasureCellPartition E (WordCells I n) := Nat.rec first next
  refine ⟨⟨A,?_,?_⟩⟩
  · intro n w
    exact (split ((A n).sub w) ((A n).measurable w)).cover
  · intro n w i
    exact Classical.choose_spec ((h.mono ((A n).sub w)).equal_partition ((A n).measurable w) I) i

variable {I : Type*} [Fintype I] [Nonempty I]
variable {μ : Measure X} {E : Set X} (A : UniformWordTree μ E I)

def UniformWordTree.labelEvent (i : ℕ) (a : I) : Set X :=
  ⋃ w : WordCells I i, (A.partition (i+1)).cells (w,a)

theorem UniformWordTree.labelEvent_measurable (i : ℕ) (a : I) :
    MeasurableSet (A.labelEvent i a) :=
  MeasurableSet.iUnion fun _ => (A.partition (i+1)).measurable _

theorem UniformWordTree.labelEvent_disjoint (i : ℕ) :
    Pairwise (Function.onFun Disjoint (A.labelEvent i)) := by
  intro a b hab
  apply disjoint_left.mpr
  rintro x ha hb
  obtain ⟨wa,hwa⟩ := mem_iUnion.mp ha
  obtain ⟨wb,hwb⟩ := mem_iUnion.mp hb
  exact disjoint_left.mp ((A.partition (i+1)).disjoint
    (fun h => hab (congrArg Prod.snd h))) hwa hwb

theorem UniformWordTree.labelEvent_cover (i : ℕ) : (⋃ a, A.labelEvent i a) = E := by
  refine Eq.trans ?_ (A.partition (i+1)).cover
  ext x
  simp only [UniformWordTree.labelEvent,mem_iUnion]
  exact ⟨fun ⟨a,w,h⟩ => ⟨(w,a),h⟩,fun ⟨⟨w,a⟩,h⟩ => ⟨a,w,h⟩⟩

theorem UniformWordTree.child_sub (i : ℕ) (w : WordCells I i) (a : I) :
    (A.partition (i+1)).cells (w,a) ⊆ (A.partition i).cells w :=
  by
    have h := subset_iUnion (fun a : I => (A.partition (i+1)).cells (w,a)) a
    rwa [A.parent i w] at h

/-- Early observations are completely determined by every later finite cell. -/
theorem UniformWordTree.earlyCell (i n : ℕ) (hin : i < n) (w : WordCells I n) :
    ∃ a, (A.partition n).cells w ⊆ A.labelEvent i a := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hin).elim
  | succ n ih =>
    change WordCells I n × I at w
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hin) with h | hh
    · obtain ⟨a,ha⟩ := ih h w.1
      exact ⟨a,(A.child_sub n w.1 w.2).trans ha⟩
    · subst i
      exact ⟨w.2,subset_iUnion (fun v : WordCells I n => (A.partition (n+1)).cells (v,w.2)) w.1⟩

theorem UniformWordTree.freshEvent_meets_cell (n : ℕ) (w : WordCells I n) (a : I) :
    (A.partition n).cells w ∩ A.labelEvent n a = (A.partition (n+1)).cells (w,a) := by
  ext x
  constructor
  · rintro ⟨hx,ha⟩
    obtain ⟨v,hv⟩ := mem_iUnion.mp ha
    have h : v = w := by
      by_contra hn
      exact disjoint_left.mp ((A.partition n).disjoint hn) ((A.child_sub n v a) hv) hx
    rwa [← h]
  · intro hx
    exact ⟨A.child_sub n w a hx,mem_iUnion.mpr ⟨w,hx⟩⟩

theorem UniformWordTree.labelEvent_mass (n : ℕ) (a : I) :
    μ (A.labelEvent n a) = μ E / (Fintype.card I : ℝ≥0∞) := by
  have hd : Pairwise (Function.onFun Disjoint (fun w : WordCells I n =>
    (A.partition (n+1)).cells (w,a))) := fun i j hn =>
      (A.partition (n+1)).disjoint (fun h => hn (congrArg Prod.fst h))
  rw [UniformWordTree.labelEvent,measure_iUnion hd (fun w => (A.partition (n+1)).measurable (w,a))]
  simp_rw [A.masses]
  have hsum := congrArg μ (A.partition n).cover
  rw [measure_iUnion (A.partition n).disjoint (A.partition n).measurable] at hsum
  simp_rw [ENNReal.div_eq_inv_mul]
  rw [ENNReal.tsum_mul_left,hsum]

/-- One pair's equality event has the independent uniform probability, with
no topological or countable generation assumption on the input space. -/
theorem UniformWordTree.pairReadout_mass (i n : ℕ) (hin : i < n) (f : I → I) :
    μ (⋃ a : I, A.labelEvent i a ∩ A.labelEvent n (f a)) = μ E / (Fintype.card I : ℝ≥0∞) := by
  classical
  choose tag htag using A.earlyCell i n hin
  let C (w : WordCells I n) := (A.partition (n+1)).cells (w,f (tag w))
  have hd : Pairwise (Function.onFun Disjoint C) := fun i j hn =>
    (A.partition (n+1)).disjoint (fun h => hn (congrArg Prod.fst h))
  have he : (⋃ a : I, A.labelEvent i a ∩ A.labelEvent n (f a)) = ⋃ w, C w := by
    ext x
    simp only [mem_iUnion,mem_inter_iff]
    constructor
    · rintro ⟨a,h1,h2⟩
      obtain ⟨w,hw⟩ := mem_iUnion.mp h2
      have ho := (A.child_sub n w (f a)) hw
      have eq : a = tag w := by
        by_contra neq
        exact disjoint_left.mp (A.labelEvent_disjoint i neq) h1 (htag w ho)
      exact ⟨w,by change x ∈ (A.partition (n+1)).cells (w,f (tag w)); simpa only [eq] using hw⟩
    · rintro ⟨w,hw⟩
      exact ⟨tag w,htag w (A.child_sub n w (f (tag w)) hw),mem_iUnion.mpr ⟨w,hw⟩⟩
  rw [he,measure_iUnion hd (fun w => (A.partition (n+1)).measurable (w,f (tag w)))]
  simp_rw [C,A.masses]
  have hsum := congrArg μ (A.partition n).cover
  rw [measure_iUnion (A.partition n).disjoint (A.partition n).measurable] at hsum
  simp_rw [ENNReal.div_eq_inv_mul]
  rw [ENNReal.tsum_mul_left,hsum]

#print axioms EventAtomlessOn.uniform_word_tree
theorem UniformWordTree.coincidence_mass (i n : ℕ) (hin : i < n) :
    μ (⋃ a : I, A.labelEvent i a ∩ A.labelEvent n a) = μ E / (Fintype.card I : ℝ≥0∞) :=
  A.pairReadout_mass i n hin id

#print axioms UniformWordTree.pairReadout_mass
#print axioms UniformWordTree.coincidence_mass
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open Set Finset
open scoped BigOperators
set_option linter.unusedSectionVars false

theorem falling_pair_convex (a z : ℤ) :
    a * (a - 1) + 2 * a * (z - a) ≤ z * (z - 1) := by
  have hp : 0 ≤ (z-a) * (z-a-1) := by
    by_cases ha : z-a ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos ha (by omega)
    · exact mul_nonneg (by omega) (by omega)
  nlinarith only [hp]

theorem balanced_occupancy_lower (k N : ℕ) (c : Fin k → ℕ) (hc : ∑ i, c i = N) :
    (k : ℤ) * ((N/k : ℕ) : ℤ) * ((N/k : ℕ) - 1 : ℤ) +
        2 * ((N/k : ℕ) : ℤ) * (N%k : ℕ) ≤
      ∑ j, (c j : ℤ) * ((c j : ℤ) - 1) := by
  let a : ℤ := (N/k : ℕ)
  let r : ℤ := (N%k : ℕ)
  have hsum : ∑ j, (c j : ℤ) = N := by exact_mod_cast hc
  have hdiv : (k : ℤ) * a + r = N := by
    dsimp [a,r]
    exact_mod_cast Nat.div_add_mod N k
  have hmain := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin k) _ => falling_pair_convex a (c j))
  have he :
      (∑ j : Fin k, (a * (a-1) + 2*a*((c j : ℤ)-a))) =
        (k : ℤ)*a*(a-1) + 2*a*r := by
    have h₁ : (∑ j : Fin k, 2*a*((c j : ℤ)-a)) = (2*a)*r := by
      rw [← Finset.mul_sum,Finset.sum_sub_distrib,hsum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,← hdiv]
      ring
    rw [Finset.sum_add_distrib,h₁,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [he] at hmain
  exact hmain

noncomputable section
variable {I C : Type*} [Fintype I] [Fintype C]

def PackingRows (p : I → C → ℝ) : Prop :=
  (∀ i a, 0 ≤ p i a) ∧ ∀ i, ∑ a, p i a = 1

def packingDelta [DecidableEq C] (a : C) (b : C) : ℝ := if b = a then 1 else 0

def packingCollision [DecidableEq I] (p : I → C → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else ∑ a, p i a * p j a

theorem packingDelta_mass [DecidableEq C] (a : C) : ∑ b, packingDelta a b = 1 := by
  classical
  unfold packingDelta
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem PackingRows.updated [DecidableEq I] [DecidableEq C] {p : I → C → ℝ}
    (h : PackingRows p) (i : I) (a : C) :
    PackingRows (Function.update p i (packingDelta a)) := by
  constructor
  · intro j b
    by_cases he : j = i
    · subst j
      rw [Function.update_self]
      unfold packingDelta
      split <;> positivity
    · simpa [Function.update_of_ne he] using h.1 j b
  · intro j
    by_cases he : j = i
    · subst j
      rw [Function.update_self,packingDelta_mass]
    · simpa [Function.update_of_ne he] using h.2 j

theorem packingDelta_weighted [DecidableEq C] (f : C → ℝ) (a : C) :
    (∑ b, f b * packingDelta b a) = f a := by
  classical
  unfold packingDelta
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem packingCollision_weighted_update [DecidableEq I] [DecidableEq C] (p : I → C → ℝ)
    (hp : PackingRows p) (u : I) :
    (∑ b, p u b * packingCollision (Function.update p u (packingDelta b))) =
      packingCollision p := by
  classical
  unfold packingCollision
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · simp [h]
  simp_rw [ite_eq_right h,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hi : i = u
  · subst i
    have hj : j ≠ u := Ne.symm h
    simp_rw [Function.update_self,Function.update_of_ne hj,← mul_assoc,← Finset.sum_mul,
      packingDelta_weighted]
  · by_cases hj : j = u
    · subst j
      simp_rw [Function.update_self,Function.update_of_ne hi]
      have he (b : C) : p u b * (p i a * packingDelta b a) =
          (p u b * packingDelta b a) * p i a := by ring
      simp_rw [he,← Finset.sum_mul,packingDelta_weighted,mul_comm]
    · simp_rw [Function.update_of_ne hi,Function.update_of_ne hj,← Finset.sum_mul,hp.2,one_mul]

theorem packingCollision_one_vertex [DecidableEq I] [DecidableEq C] (p : I → C → ℝ)
    (hp : PackingRows p) (u : I) :
    ∃ a, packingCollision (Function.update p u (packingDelta a)) ≤ packingCollision p := by
  classical
  by_contra h
  push Not at h
  have hpos : ∃ a, 0 < p u a := by
    by_contra hn
    push Not at hn
    have hz (a : C) : p u a = 0 := le_antisymm (hn a) (hp.1 u a)
    have hp' := hp.2 u
    simp [hz] at hp'
  obtain ⟨a,ha⟩ := hpos
  have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset C))
    (f := fun b => p u b * packingCollision p)
    (g := fun b => p u b * packingCollision (Function.update p u (packingDelta b)))
    (fun b _ => mul_le_mul_of_nonneg_left (h b).le (hp.1 u b))
    ⟨a,Finset.mem_univ _,mul_lt_mul_of_pos_left (h a) ha⟩
  rw [← Finset.sum_mul,hp.2,one_mul,packingCollision_weighted_update p hp] at hlt
  exact hlt.false

/-- Exact deterministic rounding of the affine collision relaxation.
The rounding is independent of any measure or pointwise selectors. -/
theorem packingCollision_vertex [DecidableEq I] [DecidableEq C] (p : I → C → ℝ)
    (hp : PackingRows p) :
    ∃ w : I → C, packingCollision (fun i => packingDelta (w i)) ≤ packingCollision p := by
  classical
  have h (S : Finset I) : ∃ q : I → C → ℝ, PackingRows q ∧
      packingCollision q ≤ packingCollision p ∧ ∀ i ∈ S, ∃ a, q i = packingDelta a := by
    induction S using Finset.induction_on with
    | empty => exact ⟨p,hp,le_rfl,by simp⟩
    | insert i S hi ih =>
      obtain ⟨q,hq,hc,hv⟩ := ih
      obtain ⟨a,ha⟩ := packingCollision_one_vertex q hq i
      refine ⟨Function.update q i (packingDelta a),hq.updated i a,ha.trans hc,?_⟩
      intro j hj
      by_cases he : j = i
      · subst j
        exact ⟨a,Function.update_self ..⟩
      · obtain ⟨b,hb⟩ := hv j ((Finset.mem_insert.mp hj).resolve_left he)
        exact ⟨b,(Function.update_of_ne he ..).trans hb⟩
  obtain ⟨q,_,hq,hv⟩ := h Finset.univ
  choose w hw using fun i => hv i (Finset.mem_univ _)
  exact ⟨w,(funext hw) ▸ hq⟩

theorem packingRows_pairwise_product_le_min [DecidableEq I] (p : I → C → ℝ)
    (hp : PackingRows p) :
    packingCollision p ≤ ∑ i, ∑ j, if i = j then 0 else ∑ a, min (p i a) (p j a) := by
  have h1 (i : I) (a : C) : p i a ≤ 1 := (Finset.single_le_sum
    (fun b _ => hp.1 i b) (Finset.mem_univ a)).trans_eq (hp.2 i)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases h : i = j
  · simp [h]
  simp only [ite_eq_right h]
  apply Finset.sum_le_sum
  intro a _
  exact le_min (mul_le_of_le_one_right (hp.1 i a) (h1 j a))
    (mul_le_of_le_one_left (hp.1 j a) (h1 i a))

#print axioms balanced_occupancy_lower
#print axioms packingCollision_weighted_update
#print axioms packingCollision_vertex
#print axioms packingRows_pairwise_product_le_min
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open Set Finset
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def packingOccupancy (w : I → J) (a : J) : ℕ :=
  (Finset.univ.filter (fun i => w i = a)).card

theorem packingOccupancy_sum (w : I → J) : ∑ a, packingOccupancy w a = Fintype.card I := by
  classical
  simp only [packingOccupancy,card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem packingOccupancy_mass (w : I → J) (a : J) :
    ∑ i, packingDelta (w i) a = (packingOccupancy w a : ℝ) := by
  unfold packingDelta packingOccupancy
  simp_rw [eq_comm (a := a)]
  exact Finset.sum_boole _ _

theorem packingCollision_vertices_count [DecidableEq I] (w : I → J) :
    packingCollision (fun i => packingDelta (w i)) =
      ∑ a, (packingOccupancy w a : ℝ) * ((packingOccupancy w a : ℝ) - 1) := by
  classical
  unfold packingCollision
  have honey (i j : I) : (if i = j then (0:ℝ) else ∑ a, packingDelta (w i) a * packingDelta (w j) a) =
      (∑ a, packingDelta (w i) a * packingDelta (w j) a) - if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst j
      have hsq (a : J) : packingDelta (w i) a * packingDelta (w i) a = packingDelta (w i) a := by
        unfold packingDelta
        split <;> simp
      simp [hsq,packingDelta_mass]
    · simp [h]
  simp_rw [honey,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one]
  have hprod : (∑ i, ∑ j, ∑ a, packingDelta (w i) a * packingDelta (w j) a) =
      ∑ a, (packingOccupancy w a : ℝ) * (packingOccupancy w a : ℝ) := by
    calc
      _ = ∑ i, ∑ a, ∑ j, packingDelta (w i) a * packingDelta (w j) a :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ j, packingDelta (w i) a * packingDelta (w j) a := Finset.sum_comm
      _ = _ := by
        simp_rw [← Finset.mul_sum,← Finset.sum_mul,packingOccupancy_mass]
  rw [hprod]
  simp_rw [mul_sub,mul_one]
  rw [Finset.sum_sub_distrib,← Nat.cast_sum,packingOccupancy_sum]

theorem packingCollision_vertices_indicator [DecidableEq I] (w : I → J) :
    packingCollision (fun i => packingDelta (w i)) =
      ∑ i, ∑ j, if i ≠ j ∧ w i = w j then (1 : ℝ) else 0 := by
  classical
  unfold packingCollision
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : i = j
  · simp [h]
  rw [ite_eq_right h]
  by_cases he : w i = w j
  · simp_rw [he]
    have hsq (a : J) : packingDelta (w j) a * packingDelta (w j) a = packingDelta (w j) a := by
      unfold packingDelta
      split <;> simp
    simp [h,hsq,packingDelta_mass]
  · rw [ite_eq_right (fun hc => he hc.2)]
    apply Finset.sum_eq_zero
    intro a _
    unfold packingDelta
    by_cases ha : a = w i
    · simp [ha,he]
    · simp [ha]

/-- For any occupancy vector summing to the right length, there is an
actual finite word with those occupancies. -/
theorem packing_word_realizes {N k : ℕ} (c : Fin k → ℕ) (h : ∑ a, c a = N) :
    ∃ w : Fin N → Fin k, ∀ a, packingOccupancy w a = c a := by
  classical
  have hc : Fintype.card (Fin N) = Fintype.card ((a : Fin k) × Fin (c a)) := by
    rw [Fintype.card_fin,Fintype.card_sigma]
    simpa using h.symm
  let e := Fintype.equivOfCardEq hc
  let w (i : Fin N) : Fin k := (e i).1
  refine ⟨w,fun a => ?_⟩
  let f (j : Fin (c a)) : Fin N := e.symm ⟨a,j⟩
  have hfi : Function.Injective f := fun _ _ h => by
    obtain h' := e.symm.injective h
    simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using h'
  have hf : (Finset.univ.filter fun i => w i = a) =
      (Finset.univ : Finset (Fin (c a))).image f := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro hi
      rcases hh : e i with ⟨b,j⟩
      have hb : b = a := by simpa [w,hh] using hi
      subst b
      exact ⟨j,by simp [f,← hh]⟩
    · rintro ⟨j,-,rfl⟩
      simp [w,f]
  rw [packingOccupancy,hf,Finset.card_image_of_injective _ hfi,Finset.card_univ,Fintype.card_fin]

/-- The exact pointwise upper bound on separation, including unequal
finite occupancy when the number of trials is not divisible by rank. -/
theorem packing_rows_collision_lower {N k : ℕ} (p : Fin N → Fin k → ℝ) (hp : PackingRows p) :
    ((k : ℝ) * ((N/k : ℕ) : ℝ) * (((N/k : ℕ) : ℝ) - 1) +
        2 * ((N/k : ℕ) : ℝ) * (N%k : ℕ)) ≤
      ∑ i, ∑ j, if i = j then 0 else ∑ a, min (p i a) (p j a) := by
  obtain ⟨w,hw⟩ := packingCollision_vertex p hp
  have hTotal : ∑ j, packingOccupancy w j = N := (packingOccupancy_sum w).trans (Fintype.card_fin N)
  have h := balanced_occupancy_lower k N (packingOccupancy w) hTotal
  have h' :
      ((k : ℝ) * ((N/k : ℕ) : ℝ) * (((N/k : ℕ) : ℝ) - 1) +
        2 * ((N/k : ℕ) : ℝ) * (N%k : ℕ)) ≤
      ∑ a, (packingOccupancy w a : ℝ) * ((packingOccupancy w a : ℝ) - 1) := by
    have he := (Int.cast_le (R := ℝ)).mpr h
    push_cast at he
    exact he
  exact (h'.trans_eq (packingCollision_vertices_count w).symm).trans
    (hw.trans (packingRows_pairwise_product_le_min p hp))

#print axioms packingCollision_vertices_count
#print axioms packingCollision_vertices_indicator
#print axioms packing_word_realizes
#print axioms packing_rows_collision_lower
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open Set Finset
open scoped BigOperators
noncomputable section

theorem finite_rank_prefix_count (k r : ℕ) (hr : r ≤ k) :
    (Finset.univ.filter (fun i : Fin k => i.val < r)).card = r := by
  let f : Fin r → Fin k := Fin.castLE hr
  have hf : Function.Injective f := fun i j hij => Fin.ext (congrArg (fun x : Fin k => x.val) hij)
  have he : (Finset.univ.filter (fun i : Fin k => i.val < r)) = (Finset.univ : Finset (Fin r)).image f := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    exact ⟨fun h => ⟨⟨i.val,h⟩,Fin.ext rfl⟩,fun ⟨j,h⟩ => h ▸ j.isLt⟩
  rw [he,Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]

/-- An actual word with rank-wise balanced multiplicities. -/
theorem balanced_word_exists (N k : ℕ) (hk : 0 < k) :
    ∃ w : Fin N → Fin k, ∀ a, packingOccupancy w a = N/k + (if a.val < N%k then 1 else 0) := by
  let c (a : Fin k) := N/k + (if a.val < N%k then 1 else 0)
  have hTotal : ∑ j, c j = N := by
    unfold c
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_boole,
      finite_rank_prefix_count k (N%k) (Nat.mod_lt N hk).le, Nat.cast_id]
    exact Nat.div_add_mod N k
  exact packing_word_realizes c hTotal

def balancedPairCount (N k : ℕ) : ℝ :=
  (k : ℝ) * ((N/k : ℕ) : ℝ) * (((N/k : ℕ) : ℝ) - 1) +
        2 * ((N/k : ℕ) : ℝ) * (N%k : ℕ)

theorem balanced_word_count {N k : ℕ} (hk : 0 < k) {w : Fin N → Fin k}
    (hw : ∀ a, packingOccupancy w a = N/k + (if a.val < N%k then 1 else 0)) :
    packingCollision (fun i => packingDelta (w i)) = balancedPairCount N k := by
  rw [packingCollision_vertices_count]
  let a : ℝ := (N/k : ℕ)
  have ht (j : Fin k) : ((packingOccupancy w j : ℕ) : ℝ) * (((packingOccupancy w j : ℕ) : ℝ)-1) =
      a*(a-1) + 2*a*(if j.val < N%k then 1 else 0) := by
    rw [hw j,Nat.cast_add]
    split
    · simp [a]
      ring
    · simp [a]
  simp_rw [ht]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,Finset.sum_boole,finite_rank_prefix_count _ _ (Nat.mod_lt N hk).le]
  unfold balancedPairCount a
  ring

theorem pair_permutation_exists {I : Type*} [DecidableEq I] {i j i' j' : I}
    (h : i ≠ j) (h' : i' ≠ j') :
    ∃ τ : Equiv.Perm I, τ i = i' ∧ τ j = j' := by
  let s := Equiv.swap i i'
  let t := Equiv.swap (s j) j'
  have hs : s i = i' := Equiv.swap_apply_left _ _
  have hs' : i' ≠ s j := fun he => h (s.injective (hs.trans he))
  exact ⟨t * s,by rw [Equiv.Perm.mul_apply,hs]; exact Equiv.swap_apply_of_ne_of_ne hs' h',
    by rw [Equiv.Perm.mul_apply]; exact Equiv.swap_apply_left _ _⟩

def permutedCoincidenceCount {I C : Type*} [Fintype I] [DecidableEq I] [DecidableEq C] (w : I → C) (i j : I) : ℝ :=
  ∑ σ : Equiv.Perm I, if w (σ i) = w (σ j) then 1 else 0

theorem permutedCoincidenceCount_eq {I C : Type*} [Fintype I] [DecidableEq I] [DecidableEq C]
    (w : I → C) {i j i' j' : I} (h : i ≠ j) (h' : i' ≠ j') :
    permutedCoincidenceCount w i j = permutedCoincidenceCount w i' j' := by
  obtain ⟨τ,hτ,hτ'⟩ := pair_permutation_exists h h'
  unfold permutedCoincidenceCount
  exact (Equiv.sum_comp (Equiv.mulRight τ) (fun σ : Equiv.Perm I =>
    if w (σ i) = w (σ j) then (1:ℝ) else 0)).symm.trans
    (Finset.sum_congr rfl fun σ _ => by simp [Equiv.Perm.mul_apply,hτ,hτ'])

theorem packingCollision_permute {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (w : I → C) (σ : Equiv.Perm I) :
    packingCollision (fun i => packingDelta (w (σ i))) = packingCollision (fun i => packingDelta (w i)) := by
  simp_rw [packingCollision_vertices_indicator]
  let f (i j : I) : ℝ := if i ≠ j ∧ w i = w j then 1 else 0
  have he (i j : I) : (if i ≠ j ∧ w (σ i) = w (σ j) then (1:ℝ) else 0) = f (σ i) (σ j) := by
    unfold f
    simp [σ.injective.eq_iff]
  simp_rw [he]
  calc
    _ = ∑ i, ∑ j, f (σ i) j := Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (f (σ i))
    _ = _ := Equiv.sum_comp σ (fun i => ∑ j, f i j)

theorem permutedCoincidenceCount_exact {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (w : I → C) {i j : I} (h : i ≠ j) :
    ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1)) * permutedCoincidenceCount w i j =
      (Fintype.card (Equiv.Perm I) : ℝ) * packingCollision (fun i => packingDelta (w i)) := by
  classical
  let f (u v : I) := if u = v then (0:ℝ) else permutedCoincidenceCount w u v
  let d := permutedCoincidenceCount w i j
  have hrow (u : I) : ∑ v, f u v = ((Fintype.card I : ℝ) - 1)*d := by
    have he (v : I) : f u v = d - if u = v then d else 0 := by
      unfold f d
      by_cases hv : u = v
      · simp [hv]
      · simp [hv,permutedCoincidenceCount_eq w hv h]
    simp_rw [he,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  have hAll : (∑ u, ∑ v, f u v) =
      (Fintype.card (Equiv.Perm I) : ℝ) * packingCollision (fun i => packingDelta (w i)) := by
    have hh (u v : I) : f u v = ∑ σ : Equiv.Perm I,
        if u ≠ v ∧ w (σ u) = w (σ v) then (1:ℝ) else 0 := by
      by_cases he : u = v
      · simp [f,he]
      · simp [f,he,permutedCoincidenceCount]
    simp_rw [hh]
    calc
      _ = ∑ u, ∑ σ : Equiv.Perm I, ∑ v, if u ≠ v ∧ w (σ u) = w (σ v) then (1:ℝ) else 0 :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ σ : Equiv.Perm I, ∑ u, ∑ v, if u ≠ v ∧ w (σ u) = w (σ v) then (1:ℝ) else 0 :=
        Finset.sum_comm
      _ = _ := by
        simp_rw [← packingCollision_vertices_indicator,packingCollision_permute]
        simp [nsmul_eq_mul]
  simp_rw [hrow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc] at hAll
  exact hAll

#print axioms balanced_word_exists
#print axioms balanced_word_count
#print axioms permutedCoincidenceCount_exact
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
variable {X I J : Type*} [MeasurableSpace X]
set_option linter.unusedSectionVars false

def MeasureCellPartition.coarsen {E : Set X} [Countable I] (A : MeasureCellPartition E I)
    (q : I → J) : MeasureCellPartition E J where
  cells j := ⋃ i : {i // q i = j}, A.cells i.1
  measurable j := MeasurableSet.iUnion fun i => A.measurable i.1
  disjoint := by
    intro a b hab
    apply disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨⟨i,hi⟩,hix⟩ := mem_iUnion.mp h₁
    obtain ⟨⟨j,hj⟩,hjx⟩ := mem_iUnion.mp h₂
    exact disjoint_left.mp (A.disjoint (fun h => hab (hi.symm.trans ((congrArg q (show i = j from h)).trans hj)))) hix hjx
  cover := by
    refine Eq.trans ?_ A.cover
    ext x
    simp only [mem_iUnion,Subtype.exists]
    exact ⟨fun ⟨_,i,_,hi⟩ => ⟨i,hi⟩,fun ⟨i,hi⟩ => ⟨q i,i,rfl,hi⟩⟩

theorem MeasureCellPartition.coarsenCoincidence {E : Set X} [Countable I] (A : MeasureCellPartition E I)
    (q r : I → J) :
    (⋃ j, (A.coarsen q).cells j ∩ (A.coarsen r).cells j) =
      ⋃ i : {i // q i = r i}, A.cells i.1 := by
  ext x
  simp only [MeasureCellPartition.coarsen,mem_iUnion,Subtype.exists,mem_inter_iff]
  constructor
  · rintro ⟨j,⟨i,hi,hix⟩,k,hk,hkx⟩
    have he : i = k := by
      by_contra hn
      exact disjoint_left.mp (A.disjoint hn) hix hkx
    subst k
    exact ⟨i,hi.trans hk.symm,hix⟩
  · rintro ⟨i,h,hi⟩
    exact ⟨q i,⟨i,rfl,hi⟩,i,h.symm,hi⟩

theorem MeasureCellPartition.filteredMass {E : Set X} [Fintype I] (A : MeasureCellPartition E I)
    (μ : Measure X) [IsFiniteMeasure μ] (q : I → Prop) [DecidablePred q] :
    (μ (⋃ i : {i // q i}, A.cells i.1)).toReal = ∑ i, if q i then (μ (A.cells i)).toReal else 0 := by
  classical
  have hd : Pairwise (Function.onFun Disjoint (fun i : {i // q i} => A.cells i.1)) :=
    fun i j h => A.disjoint (fun h' => h (Subtype.ext h'))
  rw [measure_iUnion hd (fun i => A.measurable i.1),tsum_fintype,ENNReal.toReal_sum]
  · rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter q) (fun x => by simp) (fun x => (μ (A.cells x)).toReal)).symm
  · exact fun x _ => measure_ne_top μ (A.cells x.1)

/-- The printed finite balanced point measure is physically realized
on every diffuse event, including a raw non-standard measurable space. -/
theorem EventAtomlessOn.balanced_partitions {μ : Measure X} [IsFiniteMeasure μ]
    {E : Set X} (h : EventAtomlessOn μ E) (hE : MeasurableSet E)
    (N k : ℕ) (hN : 2 ≤ N) (hk : 0 < k) :
    ∃ A : Fin N → MeasureCellPartition E (Fin k),
      ∀ i j, i ≠ j →
        (μ (⋃ a, (A i).cells a ∩ (A j).cells a)).toReal =
          (μ E).toReal * balancedPairCount N k / ((N : ℝ) * ((N : ℝ)-1)) := by
  obtain ⟨w,hw⟩ := balanced_word_exists N k hk
  obtain ⟨B,hB⟩ := h.equal_partition hE (Equiv.Perm (Fin N))
  let q (i : Fin N) (σ : Equiv.Perm (Fin N)) := w (σ i)
  refine ⟨fun i => B.coarsen (q i),?_⟩
  intro i j hij
  rw [B.coarsenCoincidence,B.filteredMass]
  have he (σ : Equiv.Perm (Fin N)) : (μ (B.cells σ)).toReal =
    (μ E).toReal / (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    rw [hB σ,ENNReal.toReal_div,ENNReal.toReal_natCast]
  simp_rw [he]
  let r : ℝ := (μ E).toReal / (Fintype.card (Equiv.Perm (Fin N)) : ℝ)
  have hswap (σ : Equiv.Perm (Fin N)) : (if q i σ = q j σ then r else 0) =
      r * (if q i σ = q j σ then 1 else 0) := by split <;> simp
  simp_rw [show (μ E).toReal / (Fintype.card (Equiv.Perm (Fin N)) : ℝ) = r from rfl,
    hswap,← Finset.mul_sum]
  change r * permutedCoincidenceCount w i j = _
  have hC := permutedCoincidenceCount_exact w hij
  rw [balanced_word_count hk hw] at hC
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have hNr : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    linarith
  have hCard : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Equiv.Perm (Fin N))
  simp only [Fintype.card_fin] at hC
  have hC' : permutedCoincidenceCount w i j =
      ((Fintype.card (Equiv.Perm (Fin N)) : ℝ) * balancedPairCount N k) /
        ((N : ℝ) * ((N : ℝ)-1)) :=
    (eq_div_iff (mul_ne_zero hN0 hN1)).mpr (by simpa [mul_comm] using hC)
  rw [hC']
  unfold r
  field_simp

#print axioms MeasureCellPartition.filteredMass
#print axioms EventAtomlessOn.balanced_partitions
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter Finset InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 180000

variable {P : Y → Measure S} {p : S → X} {μ : Measure X} [IsFiniteMeasure μ]
variable {L : Set X} {N : X → ℕ}
variable (z : PositiveSimplexNormalForm P p μ L (fun j => L ∩ {x | j < N x}))
variable (hp : Measurable p) (hL : MeasurableSet L) (hN : Measurable N)

def simplexWeightLift (z : PositiveSimplexNormalForm P p μ L (fun j => L ∩ {x | j < N x}))
    (f : ℕ → X → ℝ≥0∞) : Measure S := Measure.sum (finiteRowDensityLaw z f)

include hp hL hN in
theorem simplexWeightLift_exact {f : ℕ → X → ℝ≥0∞} (hf : finiteRowWeights μ L N f) :
    (simplexWeightLift z f).map p = μ.restrict L ∧ CountablyGeneratedAC P (simplexWeightLift z f) :=
  finiteRow_density_lift z hp hL hN f hf

include hp hL hN in
theorem simplexWeightLift_pairOverlap {f g : ℕ → X → ℝ≥0∞}
    (hf : finiteRowWeights μ L N f) (hg : finiteRowWeights μ L N g) :
    (simplexWeightLift z f ⊓ simplexWeightLift z g) univ =
      ∫⁻ x, ∑' a, min (f a x) (g a x) ∂(μ.restrict L) := by
  let w := simplexWeightLift z g
  have hw := simplexWeightLift_exact z hp hL hN hg
  let : IsFiniteMeasure w := measure_solidHull_finite hp (hw.1.trans_le Measure.restrict_le_self)
  apply finiteRow_overlap_formula z hp hL hN w f g hf hg.1
  intro a
  rw [show w.restrict (z.carrier a) = finiteRowDensityLaw z g a from finiteRow_density_restrict z g a]
  let := z.row_finite hp a
  let : IsFiniteMeasure ((z.row a).withDensity (g a ∘ p)) :=
    isFiniteMeasure_of_le w (Measure.le_sum (finiteRowDensityLaw z g) a)
  exact (Measure.withDensity_rnDeriv_eq _ _ (withDensity_absolutelyContinuous _ _)).symm

include hp hL hN in
theorem simplexWeightLift_represents_original [∀ y, IsFiniteMeasure (P y)]
    (hP : ∀ y, (P y).map p = μ) (y : Y) :
    ∃ f, finiteRowWeights μ L N f ∧ simplexWeightLift z f = (P y).restrict (p ⁻¹' L) := by
  apply finiteRow_density_all z hp hL hN
  · exact (CountablyGeneratedAC.generator P y).mono Measure.restrict_le_self
  · rw [← Measure.restrict_map hp hL,hP]

/-- A physically normalized simplex vertex for a raw measurable selection
of its available label. -/
def simplexVertexWeights (s : X → ℕ) (j : ℕ) (x : X) : ℝ≥0∞ :=
  if s x = j then 1 else 0

theorem simplexVertexWeights_measurable {s : X → ℕ} (hs : Measurable s) (j : ℕ) :
    Measurable (simplexVertexWeights s j) :=
  Measurable.ite (measurableSet_eq_fun hs measurable_const) measurable_const measurable_const

theorem simplexVertexWeights_sum (s : X → ℕ) (x : X) :
    (∑' j, simplexVertexWeights s j x) = 1 := by
  rw [tsum_eq_single (s x)]
  · simp [simplexVertexWeights]
  · intro j hj
    simp [simplexVertexWeights,Ne.symm hj]

/-- Cut-invalid labels are set to zero outside the active list, so the
formula has literal pointwise row masks even away from the full-mass patch. -/
def simplexMaskedVertex (N s : X → ℕ) (j : ℕ) (x : X) : ℝ≥0∞ :=
  if j < N x then simplexVertexWeights s j x else 0

theorem simplexMaskedVertex_valid (hN : Measurable N) {s : X → ℕ} (hs : Measurable s)
    (ha : ∀ᵐ x ∂μ.restrict L, s x < N x) :
    finiteRowWeights μ L N (simplexMaskedVertex N s) := by
  refine ⟨fun j => Measurable.ite (finiteRow_mask_measurable hN j) (simplexVertexWeights_measurable hs j)
    measurable_const,fun x j h => by simp [simplexMaskedVertex,h],?_⟩
  filter_upwards [ha] with x hx
  have he (j : ℕ) : simplexMaskedVertex N s j x = simplexVertexWeights s j x := by
    by_cases hj : j < N x
    · simp [simplexMaskedVertex,hj]
    · have heq : s x ≠ j := fun he => hj (he ▸ hx)
      simp [simplexMaskedVertex,hj,simplexVertexWeights,heq]
  simp_rw [he]
  exact simplexVertexWeights_sum s x

theorem simplexMaskedVertex_pair (N s t : X → ℕ) (x : X) (hs : s x < N x) (ht : t x < N x) :
    ∑' j, min (simplexMaskedVertex N s j x) (simplexMaskedVertex N t j x) =
      if s x = t x then 1 else 0 := by
  rw [tsum_eq_single (s x)]
  · by_cases he : s x = t x
    · simp [simplexMaskedVertex,simplexVertexWeights,ht,he]
    · simp [simplexMaskedVertex,simplexVertexWeights,hs,Ne.symm he,he]
  · intro j hj
    by_cases he : j < N x <;> simp [simplexMaskedVertex,simplexVertexWeights,he,Ne.symm hj]

theorem overlapDistance_cut_add (u v : Measure S) [IsFiniteMeasure u] [IsFiniteMeasure v]
    {C : Set S} (hC : MeasurableSet C) :
    overlapDistance u v = overlapDistance (u.restrict C) (v.restrict C) +
      overlapDistance (u.restrict Cᶜ) (v.restrict Cᶜ) := by
  have h₁ := congrArg (fun m : Measure S => m univ) (Measure.restrict_add_restrict_compl (μ := u) hC)
  have h₂ := finite_measure_cutOverlap u v hC
  unfold overlapDistance
  simp only [Measure.add_apply] at h₁
  rw [← h₁,h₂]
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  ring

theorem overlapDistance_nonneg (u v : Measure S) [IsFiniteMeasure u] :
    0 ≤ overlapDistance u v :=
  sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top u univ) ((inf_le_left : u ⊓ v ≤ u) univ))

theorem overlapDistance_le_mass (u v : Measure S) :
    overlapDistance u v ≤ (u univ).toReal := sub_le_self _ ENNReal.toReal_nonneg

end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y I : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000

def positiveRankBlock (L : Set X) (N : X → ℕ) (k : ℕ) : Set X :=
  L ∩ {x | N x = k+1}

theorem positiveRankBlock_measurable {L : Set X} (hL : MeasurableSet L) {N : X → ℕ}
    (hN : Measurable N) (k : ℕ) : MeasurableSet (positiveRankBlock L N k) :=
  hL.inter (measurableSet_eq_fun hN measurable_const)

theorem positiveRankBlock_disjoint (L : Set X) (N : X → ℕ) :
    Pairwise (Function.onFun Disjoint (positiveRankBlock L N)) := by
  intro k m hn
  exact disjoint_left.mpr (fun x hx hy => hn (Nat.succ.inj (hx.2.symm.trans hy.2)))

theorem positiveRankBlock_covers_ae (μ : Measure X) {L : Set X} (hL : MeasurableSet L)
    {N : X → ℕ} (h : ∀ᵐ x ∂μ.restrict L, 0 < N x) :
    (⋃ k, positiveRankBlock L N k) =ᵐ[μ] L := by
  filter_upwards [(ae_restrict_iff' hL).mp h] with x hx
  refine propext ⟨fun hw => (mem_iUnion.mp hw).choose_spec.1,?_⟩
  intro hLx
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hx hLx))
  exact mem_iUnion.mpr ⟨k,⟨hLx,hk⟩⟩

/-- Paste choices on genuine measurable finite-rank blocks to one
measurable selector, with an arbitrary default only off those blocks. -/
theorem rankBlock_selectors {L : Set X} {N : X → ℕ}
    (A : ∀ k, I → MeasureCellPartition (positiveRankBlock L N k) (Fin (k+1))) :
    ∃ s : I → X → ℕ, (∀ i, Measurable (s i)) ∧
      ∀ k i a x, x ∈ (A k i).cells a → s i x = a.val := by
  classical
  let E (i : I) (j : ℕ) := ⋃ k, if h : j < k+1 then (A k i).cells ⟨j,h⟩ else ∅
  have hm (i : I) (j : ℕ) : MeasurableSet (E i j) :=
    MeasurableSet.iUnion fun k => by split; exact (A k i).measurable _; exact MeasurableSet.empty
  choose s hsm hsel using fun i =>
    measurable_first_nat (E := fun x j => x ∈ E i j) (fun j => hm i j)
  refine ⟨s,hsm,fun k i a x hx => ?_⟩
  have hex : ∃ j, x ∈ E i j := by
    refine ⟨a.val,mem_iUnion.mpr ⟨k,?_⟩⟩
    rw [dite_eq_left a.isLt]
    exact hx
  obtain ⟨m,hm⟩ := mem_iUnion.mp (hsel i x hex)
  have hm' : s i x < m+1 := by by_contra h; simp [h] at hm
  have hcell : x ∈ (A m i).cells ⟨s i x,hm'⟩ := by simpa [hm'] using hm
  have he : m = k := by
    by_contra hn
    exact disjoint_left.mp (positiveRankBlock_disjoint L N hn) ((A m i).sub _ hcell) ((A k i).sub _ hx)
  subst m
  have ha : (⟨s i x,hm'⟩ : Fin (k+1)) = a := by
    by_contra hn
    exact disjoint_left.mp ((A k i).disjoint hn) hcell hx
  exact congrArg Fin.val ha

theorem rankBlock_selectors_active {L : Set X} {N : X → ℕ}
    (A : ∀ k, I → MeasureCellPartition (positiveRankBlock L N k) (Fin (k+1)))
    (s : I → X → ℕ)
    (hs : ∀ k i a x, x ∈ (A k i).cells a → s i x = a.val)
    {k : ℕ} {x : X} (hx : x ∈ positiveRankBlock L N k) (i : I) : s i x < N x := by
  have he : x ∈ ⋃ a, (A k i).cells a := by rwa [(A k i).cover]
  obtain ⟨a,ha⟩ := mem_iUnion.mp he
  rw [hs k i a x ha,hx.2]
  exact a.isLt

theorem rankBlock_selectors_agreement {L : Set X} {N : X → ℕ}
    (A : ∀ k, I → MeasureCellPartition (positiveRankBlock L N k) (Fin (k+1)))
    (s : I → X → ℕ)
    (hs : ∀ k i a x, x ∈ (A k i).cells a → s i x = a.val)
    (k : ℕ) (i j : I) :
    {x | s i x = s j x} ∩ positiveRankBlock L N k =
      ⋃ a, (A k i).cells a ∩ (A k j).cells a := by
  ext x
  constructor
  · intro h
    obtain ⟨hi,hk⟩ := h
    have hi' : x ∈ ⋃ a, (A k i).cells a := by rwa [(A k i).cover]
    have hj' : x ∈ ⋃ a, (A k j).cells a := by rwa [(A k j).cover]
    obtain ⟨a,ha⟩ := mem_iUnion.mp hi'
    obtain ⟨b,hb⟩ := mem_iUnion.mp hj'
    have he : a = b := Fin.ext ((hs k i a x ha).symm.trans (hi.trans (hs k j b x hb)))
    exact mem_iUnion.mpr ⟨a,⟨ha,he.symm ▸ hb⟩⟩
  · intro h
    obtain ⟨a,ha,hb⟩ := mem_iUnion.mp h
    exact ⟨(hs k i a x ha).trans (hs k j a x hb).symm,(A k i).sub a ha⟩

theorem rankBlock_measure_sum (μ : Measure X) {L : Set X} (hL : MeasurableSet L)
    {N : X → ℕ} (hN : Measurable N) (hpos : ∀ᵐ x ∂μ.restrict L, 0 < N x) :
    μ.restrict L = Measure.sum (fun k => μ.restrict (positiveRankBlock L N k)) :=
  (Measure.restrict_congr_set (positiveRankBlock_covers_ae μ hL hpos)).symm.trans
    (Measure.restrict_iUnion (positiveRankBlock_disjoint L N) (positiveRankBlock_measurable hL hN))

variable {P : Y → Measure S} {p : S → X} {μ : Measure X} [IsFiniteMeasure μ]
variable {L : Set X} {N : X → ℕ}
variable (z : PositiveSimplexNormalForm P p μ L (fun j => L ∩ {x | j < N x}))
variable (hp : Measurable p) (hL : MeasurableSet L) (hN : Measurable N)

include z hp hL hN in
theorem physical_rank_partition_overlap
    (hpos : ∀ᵐ x ∂μ.restrict L, 0 < N x)
    (A : ∀ k, I → MeasureCellPartition (positiveRankBlock L N k) (Fin (k+1))) :
    ∃ u : I → Measure S, (∀ i, CountablyGeneratedAC P (u i) ∧ (u i).map p = μ.restrict L) ∧
      ∀ i j, (u i ⊓ u j) univ = ∑' k, μ (⋃ a, (A k i).cells a ∩ (A k j).cells a) := by
  classical
  obtain ⟨s,hsm,hs⟩ := rankBlock_selectors A
  let f (i : I) := simplexMaskedVertex N (s i)
  have hsa (i : I) : ∀ᵐ x ∂μ.restrict L, s i x < N x := by
    filter_upwards [hpos,ae_restrict_mem hL] with x hx hxl
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx)
    exact rankBlock_selectors_active A s hs (k := k) ⟨hxl,hk⟩ i
  have hf (i : I) : finiteRowWeights μ L N (f i) := simplexMaskedVertex_valid hN (hsm i) (hsa i)
  let u (i : I) := simplexWeightLift z (f i)
  refine ⟨u,fun i => (simplexWeightLift_exact z hp hL hN (hf i)).symm,?_⟩
  intro i j
  have hmeas : MeasurableSet {x | s i x = s j x} := measurableSet_eq_fun (hsm i) (hsm j)
  calc
    _ = ∫⁻ x, ∑' a, min (f i a x) (f j a x) ∂(μ.restrict L) :=
      simplexWeightLift_pairOverlap z hp hL hN (hf i) (hf j)
    _ = ∫⁻ x, {x | s i x = s j x}.indicator (1 : X → ℝ≥0∞) x ∂(μ.restrict L) := by
      apply lintegral_congr_ae
      filter_upwards [hsa i,hsa j] with x hxi hxj
      simpa only [Set.indicator_apply,mem_ofPred_eq,Pi.one_apply,f] using
        simplexMaskedVertex_pair N (s i) (s j) x hxi hxj
    _ = (μ.restrict L) {x | s i x = s j x} := by
      rw [lintegral_indicator hmeas]
      change (∫⁻ _ in {x | s i x = s j x}, (1:ℝ≥0∞) ∂(μ.restrict L)) = _
      rw [setLIntegral_const,one_mul]
    _ = _ := by
      rw [rankBlock_measure_sum μ hL hN hpos,Measure.sum_apply _ hmeas]
      exact tsum_congr fun k => by rw [Measure.restrict_apply hmeas,rankBlock_selectors_agreement A s hs]

#print axioms physical_rank_partition_overlap
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

def balancedFraction (m k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (balancedPairCount m k / ((m : ℝ) * ((m : ℝ)-1)))

theorem balancedPairCount_bounds (m k : ℕ) (hk : 0 < k) :
    0 ≤ balancedPairCount m k ∧ balancedPairCount m k ≤ (m : ℝ) * ((m : ℝ)-1) := by
  obtain ⟨w,hw⟩ := balanced_word_exists m k hk
  rw [← balanced_word_count hk hw,packingCollision_vertices_indicator]
  constructor
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split <;> positivity
  · have hrow (i : Fin m) :
      (∑ j : Fin m, if i ≠ j ∧ w i = w j then (1:ℝ) else 0) ≤ (m : ℝ)-1 := by
      have ht (j : Fin m) : (if i ≠ j ∧ w i = w j then (1:ℝ) else 0) ≤ 1 - if i = j then 1 else 0 := by
        by_cases h : i = j <;> by_cases h' : w i = w j <;> simp [h,h']
      have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => ht j)
      simpa [Finset.sum_sub_distrib,Finset.sum_ite_eq,nsmul_eq_mul] using h
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)).trans_eq
      (by simp [nsmul_eq_mul]; ring)

theorem balancedFraction_bounds {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k) :
    balancedFraction m k ≤ 1 := by
  have hp : 0 < (m : ℝ)*((m : ℝ)-1) := by
    have ht : (2:ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact mul_pos (by linarith) (by linarith)
  calc
    balancedFraction m k ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal
      ((div_le_iff₀ hp).mpr (by simpa using (balancedPairCount_bounds m k hk).2))
    _ = 1 := ENNReal.ofReal_one

theorem balancedFraction_rankOne {m : ℕ} (hm : 2 ≤ m) :
    balancedFraction m 1 = 1 := by
  have hn : (m : ℝ)*((m : ℝ)-1) ≠ 0 := by
    have ht : (2:ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact ne_of_gt (mul_pos (by linarith) (by linarith))
  unfold balancedFraction balancedPairCount
  rw [Nat.div_one,Nat.mod_one]
  simp only [Nat.cast_one,Nat.cast_zero,mul_zero,add_zero,one_mul]
  rw [div_self hn,ENNReal.ofReal_one]

theorem EventAtomlessOn.balanced_partitions_enn {μ : Measure X} [IsFiniteMeasure μ]
    {E : Set X} (h : EventAtomlessOn μ E) (hE : MeasurableSet E)
    (m k : ℕ) (hm : 2 ≤ m) (hk : 0 < k) :
    ∃ A : Fin m → MeasureCellPartition E (Fin k), ∀ i j, i ≠ j →
      μ (⋃ a, (A i).cells a ∩ (A j).cells a) = μ E * balancedFraction m k := by
  obtain ⟨A,hA⟩ := h.balanced_partitions hE m k hm hk
  refine ⟨A,fun i j hij => ?_⟩
  have hfrac : balancedFraction m k ≠ ∞ := ne_top_of_le_ne_top (by simp) (balancedFraction_bounds hm hk)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (ENNReal.mul_ne_top (measure_ne_top μ _) hfrac)).mp
  have hp : 0 ≤ (m : ℝ)*((m : ℝ)-1) := by
    have ht : (2:ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact mul_nonneg (by linarith) (by linarith)
  rw [hA i j hij,ENNReal.toReal_mul,balancedFraction,ENNReal.toReal_ofReal (div_nonneg
    (balancedPairCount_bounds m k hk).1 hp),mul_div_assoc]

variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X → ℕ} (M : DominationModel P p μ L U N)

def balancedLayerOverlap (μ : Measure X) (L : Set X) (N : X → ℕ) (m : ℕ) : ℝ≥0∞ :=
  ∑' k, μ (positiveRankBlock L N k) * balancedFraction m (k+1)

def packingBalancedValue (μ : Measure X) (L : Set X) (N : X → ℕ) (m : ℕ) : ℝ :=
  (μ univ).toReal - (balancedLayerOverlap μ L N m).toReal

theorem packing_disjoint_rows_meet {u v : Measure S} {C D : Set S} (hC : MeasurableSet C)
    (hcd : Disjoint C D) (hu : u Cᶜ = 0) (hv : v Dᶜ = 0) : u ⊓ v = 0 := by
  have hz : v C = 0 := measure_mono_null (fun x hx hy => disjoint_left.mp hcd hx hy) hv
  rw [finite_measure_supported_overlap u v hC hu,Measure.restrict_zero_set hz]
  exact le_antisymm inf_le_right (Measure.zero_le _)

include hp hP hFull M in
theorem DominationModel.packingBalanced_realized (m : ℕ) (hm : 2 ≤ m)
    (hDiffuse : ∀ k : ℕ, 0 < k → EventAtomlessOn μ (positiveRankBlock L N k)) :
    ∃ y : Fin m → Y, ∀ i j, i ≠ j →
      overlapDistance (P (y i)) (P (y j)) = packingBalancedValue μ L N m := by
  classical
  have parts (k : ℕ) :
      ∃ A : Fin m → MeasureCellPartition (positiveRankBlock L N k) (Fin (k+1)),
        ∀ i j, i ≠ j →
          μ (⋃ a, (A i).cells a ∩ (A j).cells a) =
            μ (positiveRankBlock L N k) * balancedFraction m (k+1) := by
    by_cases hk : 0 < k
    · exact (hDiffuse k hk).balanced_partitions_enn
        (positiveRankBlock_measurable M.measurableL M.measurableN k) m (k+1) hm (Nat.succ_pos _)
    · have he : k = 0 := Nat.eq_zero_of_not_pos hk
      subst k
      let A : MeasureCellPartition (positiveRankBlock L N 0) (Fin 1) :=
        ⟨fun _ => positiveRankBlock L N 0,fun _ => positiveRankBlock_measurable M.measurableL M.measurableN 0,
          fun i j h => (h ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim,
          by ext x; exact ⟨fun hx => (mem_iUnion.mp hx).choose_spec,fun hx => mem_iUnion.mpr ⟨0,hx⟩⟩⟩
      have hc : (⋃ a : Fin 1, A.cells a ∩ A.cells a) = positiveRankBlock L N 0 := by
        simpa only [inter_self] using A.cover
      exact ⟨fun _ => A,fun _ _ _ => by rw [hc,balancedFraction_rankOne hm,mul_one]⟩
  choose A hA using parts
  obtain ⟨u,hu,huOverlap⟩ := physical_rank_partition_overlap M.simplex hp M.measurableL M.measurableN M.positiveN A
  have addRows (i : Fin m) : ∃ y, P y = u i + M.diffuseRow i.val ∧
      (P y).restrict (p ⁻¹' L) = u i ∧ (P y).restrict (p ⁻¹' Lᶜ) = M.diffuseRow i.val :=
    domination_finitePartial_patch P hp μ hFull M.measurableL _ (hu i).1 (hu i).2 _
      (M.diffuseSpec i.val).1.1 ((M.diffuseSpec i.val).1.2.trans M.complements.symm)
  choose y he hy hy' using addRows
  refine ⟨y,fun i j hij => ?_⟩
  have h0 : M.diffuseRow i.val ⊓ M.diffuseRow j.val = 0 :=
    packing_disjoint_rows_meet (M.diffuseMeasurable i.val)
      (M.diffuseDisjoint (fun h => hij (Fin.ext h))) (M.diffuseSpec i.val).2 (M.diffuseSpec j.val).2
  have hMeet : (P (y i) ⊓ P (y j)) univ = balancedLayerOverlap μ L N m := by
    rw [finite_measure_cutOverlap _ _ (hp M.measurableL),hy,hy,← preimage_compl,hy',hy',h0]
    simp only [Measure.coe_zero,Pi.zero_apply,add_zero]
    rw [huOverlap,balancedLayerOverlap]
    exact tsum_congr fun k => hA k i j hij
  unfold overlapDistance packingBalancedValue
  rw [hMeet,domination_liftMass P hp μ hP]

#print axioms DominationModel.packingBalanced_realized
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

def packingMassAt {m : ℕ} (f : Fin m → ℕ → X → ℝ≥0∞) (i j : Fin m) (x : X) : ℝ≥0∞ :=
  if i = j then 0 else ∑' a, min (f i a x) (f j a x)

theorem packingMassAt_measurable {m : ℕ} {f : Fin m → ℕ → X → ℝ≥0∞}
    (hf : ∀ i a, Measurable (f i a)) (i j : Fin m) : Measurable (packingMassAt f i j) := by
  unfold packingMassAt
  split
  · exact measurable_const
  · set_option linter.deprecated false in
    exact Measurable.ennreal_tsum (fun a => (hf i a).min (hf j a))

theorem packingMassAt_pointwise {m k : ℕ} {f : Fin m → ℕ → X → ℝ≥0∞} {x : X}
    (hf0 : ∀ i a, ¬ a < k → f i a x = 0)
    (hf1 : ∀ i, ∑' a, f i a x = 1) :
    ENNReal.ofReal (balancedPairCount m k) ≤ ∑ i, ∑ j, packingMassAt f i j x := by
  let v (i : Fin m) (a : Fin k) := (f i a.val x).toReal
  have hle (i : Fin m) (a : ℕ) : f i a x ≤ 1 := (ENNReal.le_tsum a).trans_eq (hf1 i)
  have hn (i : Fin m) (a : ℕ) : f i a x ≠ ∞ := ne_top_of_le_ne_top (by simp) (hle i a)
  have hv : PackingRows v := by
    refine ⟨fun _ _ => ENNReal.toReal_nonneg,fun i => ?_⟩
    unfold v
    rw [← ENNReal.toReal_sum (fun (a : Fin k) _ => hn i a),(Fin.sum_univ_eq_sum_range (fun a => f i a x) k)]
    have hh : (∑' a : ℕ, f i a x) = ∑ a ∈ Finset.range k, f i a x :=
      tsum_eq_sum (s := Finset.range k) (fun a ha => hf0 i a (fun hh => ha (Finset.mem_range.mpr hh)))
    rw [← hh,hf1]
    exact ENNReal.toReal_one
  have hM (i j : Fin m) : packingMassAt f i j x ≤ 1 := by
    unfold packingMassAt
    split
    · simp
    · exact (ENNReal.tsum_le_tsum (fun a => min_le_left _ _)).trans_eq (hf1 i)
  have hne (i j : Fin m) : packingMassAt f i j x ≠ ∞ := ne_top_of_le_ne_top (by simp) (hM i j)
  have hF (i : Fin m) : (∑ j, packingMassAt f i j x) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr (fun j _ => hne i j)
  apply (ENNReal.ofReal_le_iff_le_toReal (ENNReal.sum_ne_top.mpr (fun i _ => hF i))).mpr
  rw [ENNReal.toReal_sum (fun i _ => hF i)]
  simp_rw [ENNReal.toReal_sum (fun j _ => hne _ j)]
  have he (i j : Fin m) :
      (packingMassAt f i j x).toReal = if i=j then 0 else ∑ a, min (v i a) (v j a) := by
    by_cases h : i = j
    · simp [packingMassAt,h]
    · rw [packingMassAt,ite_eq_right h,ite_eq_right h,
        tsum_eq_sum (s := Finset.range k) (fun a ha => by simp [hf0 i a
          (fun hh => ha (Finset.mem_range.mpr hh))])]
      rw [ENNReal.toReal_sum (fun a _ => ne_top_of_le_ne_top (hn i a) (min_le_left _ _))]
      change _ = ∑ a : Fin k, (fun n => min (f i n x).toReal (f j n x).toReal) a.val
      rw [Fin.sum_univ_eq_sum_range (fun n => min (f i n x).toReal (f j n x).toReal) k]
      exact Finset.sum_congr rfl fun a _ => ENNReal.toReal_min (hn i a) (hn j a)
  simp_rw [he]
  exact packing_rows_collision_lower v hv

def packingOrderedCount (m : ℕ) : ℝ := (m : ℝ) * ((m : ℝ) - 1)

theorem packingOrderedCount_pos {m : ℕ} (hm : 2 ≤ m) : 0 < packingOrderedCount m := by
  have h : (2:ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact mul_pos (by linarith) (by linarith)

theorem balancedFraction_times {m k : ℕ} (hm : 2 ≤ m) (_hk : 0 < k) :
    ENNReal.ofReal (packingOrderedCount m) * balancedFraction m k = ENNReal.ofReal (balancedPairCount m k) := by
  rw [balancedFraction,← ENNReal.ofReal_mul (packingOrderedCount_pos hm).le]
  change ENNReal.ofReal (packingOrderedCount m * (balancedPairCount m k / packingOrderedCount m)) = _
  congr 1
  exact mul_div_cancel₀ _ (packingOrderedCount_pos hm).ne'

variable {P : Y → Measure S} {p : S → X} {μ : Measure X} [IsFiniteMeasure μ]
variable {L : Set X} {N : X → ℕ}

theorem packingMassAt_layer_sum {m : ℕ} (hm : 2 ≤ m) {f : Fin m → ℕ → X → ℝ≥0∞}
    (hf : ∀ i, finiteRowWeights μ L N (f i))
    (hL : MeasurableSet L) (hN : Measurable N) (hpos : ∀ᵐ x ∂μ.restrict L, 0 < N x) :
    ENNReal.ofReal (packingOrderedCount m) * balancedLayerOverlap μ L N m ≤
      ∑ i, ∑ j, ∫⁻ x, packingMassAt f i j x ∂(μ.restrict L) := by
  have hsum := rankBlock_measure_sum μ hL hN hpos
  let G (x : X) := ∑ (i : Fin m), ∑ (j : Fin m), packingMassAt f i j x
  have hg (i j : Fin m) : Measurable (packingMassAt f i j) :=
    packingMassAt_measurable (fun i a => (hf i).1 a) i j
  have hG : (∫⁻ x, G x ∂(μ.restrict L)) = ∑ i, ∑ j, ∫⁻ x, packingMassAt f i j x ∂(μ.restrict L) := by
    unfold G
    rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hg i j))]
    exact Finset.sum_congr rfl (fun i _ => lintegral_finsetSum _ (fun j _ => hg i j))
  have hW (k : ℕ) : μ (positiveRankBlock L N k) *
      ENNReal.ofReal (balancedPairCount m (k+1)) ≤
      ∫⁻ x, G x ∂(μ.restrict (positiveRankBlock L N k)) := by
    have hle : ∀ᵐ x ∂μ.restrict (positiveRankBlock L N k),
        ENNReal.ofReal (balancedPairCount m (k+1)) ≤ G x := by
      have hf1 : ∀ᵐ x ∂μ.restrict (positiveRankBlock L N k), ∀ i, ∑' a, f i a x = 1 := by
        rw [← Measure.restrict_restrict_of_subset
          (show positiveRankBlock L N k ⊆ L from inter_subset_left)]
        exact ae_restrict_of_ae (ae_all_iff.mpr fun i => (hf i).2.2)
      filter_upwards [hf1,ae_restrict_mem (positiveRankBlock_measurable hL hN k)] with x hx hk
      exact packingMassAt_pointwise (fun i a ha => (hf i).2.1 x a (hk.2.symm ▸ ha)) hx
    rw [mul_comm,← setLIntegral_const]
    exact lintegral_mono_ae hle
  rw [← hG,hsum,lintegral_sum_measure,balancedLayerOverlap,ENNReal.tsum_mul_left.symm]
  exact ENNReal.tsum_le_tsum fun k => by
    rw [← mul_assoc,mul_comm (ENNReal.ofReal (packingOrderedCount m)),mul_assoc,balancedFraction_times hm (Nat.succ_pos _)]
    exact hW k

theorem balancedLayerOverlap_le {m : ℕ} (hm : 2 ≤ m) (hL : MeasurableSet L) (hN : Measurable N)
    (hpos : ∀ᵐ x ∂μ.restrict L, 0 < N x) :
    balancedLayerOverlap μ L N m ≤ μ L := by
  unfold balancedLayerOverlap
  calc
    _ ≤ ∑' k, μ (positiveRankBlock L N k) := ENNReal.tsum_le_tsum fun k =>
      mul_le_of_le_one_right' (balancedFraction_bounds hm (Nat.succ_pos _))
    _ = _ := by
      have he := congrArg (fun u : Measure X => u univ) (rankBlock_measure_sum μ hL hN hpos)
      simpa only [Measure.sum_apply _ MeasurableSet.univ,Measure.restrict_apply MeasurableSet.univ,univ_inter] using he.symm

#print axioms packingMassAt_pointwise
#print axioms packingMassAt_layer_sum
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000

theorem packingOrderedCount_sum {m : ℕ} (a : ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, if i=j then 0 else a) = packingOrderedCount m * a := by
  have f (i j : Fin m) : (if i=j then 0 else a) = a - if i=j then a else 0 := by
    split <;> simp
  simp_rw [f,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,packingOrderedCount]
  ring

variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ y, (P y).map p = μ)
variable {L U : Set X} {N : X → ℕ} (M : DominationModel P p μ L U N)

include hp hP M in
theorem DominationModel.packingBalanced_upper (m : ℕ) (hm : 2 ≤ m) (y : Fin m → Y) :
    ∃ i j, i ≠ j ∧ overlapDistance (P (y i)) (P (y j)) ≤ packingBalancedValue μ L N m := by
  classical
  choose f hf hf' using fun i : Fin m => simplexWeightLift_represents_original M.simplex hp
    M.measurableL M.measurableN hP (y i)
  let B := balancedLayerOverlap μ L N m
  let d := packingOrderedCount m
  let q (i j : Fin m) : ℝ≥0∞ := if i=j then 0 else (P (y i) ⊓ P (y j)) univ
  have hq0 (i j : Fin m) : q i j ≠ ∞ := by
    unfold q
    split
    · simp
    · exact measure_ne_top _ _
  have hi (i j : Fin m) : (∫⁻ x, packingMassAt f i j x ∂(μ.restrict L)) ≤ q i j := by
    by_cases he : i = j
    · simp [packingMassAt,q,he]
    · rw [show q i j = (P (y i) ⊓ P (y j)) univ by simp [q,he]]
      have heq := simplexWeightLift_pairOverlap M.simplex hp M.measurableL M.measurableN (hf i) (hf j)
      rw [hf' i,hf' j] at heq
      rw [show (fun x => packingMassAt f i j x) = (fun x => ∑' a, min (f i a x) (f j a x))
        from funext fun _ => ite_eq_right he,← heq,← finite_measure_restrict_meet _ _ (hp M.measurableL)]
      exact Measure.restrict_le_self _
  have hbig : ENNReal.ofReal d * B ≤ ∑ i, ∑ j, q i j :=
    (packingMassAt_layer_sum hm hf M.measurableL M.measurableN M.positiveN).trans
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hi i j)
  have hfinB : B ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μ L)
    (balancedLayerOverlap_le hm M.measurableL M.measurableN M.positiveN)
  have hfin (i : Fin m) : (∑ j, q i j) ≠ ∞ := ENNReal.sum_ne_top.mpr (fun j _ => hq0 i j)
  have hr := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinB)
    (ENNReal.sum_ne_top.mpr (fun i _ => hfin i))).mpr hbig
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (packingOrderedCount_pos hm).le,
    ENNReal.toReal_sum (fun i _ => hfin i)] at hr
  simp_rw [ENNReal.toReal_sum (fun j _ => hq0 _ j)] at hr
  by_contra hall
  have hlt (i j : Fin m) (he : i ≠ j) : (q i j).toReal < B.toReal := by
    have hv : packingBalancedValue μ L N m < overlapDistance (P (y i)) (P (y j)) :=
      lt_of_not_ge (fun h => hall ⟨i,j,he,h⟩)
    rw [packingBalancedValue,overlapDistance,domination_liftMass P hp μ hP] at hv
    rw [show q i j = (P (y i) ⊓ P (y j)) univ by simp [q,he]]
    linarith only [hv]
  have hlocal (i j : Fin m) : (q i j).toReal ≤ if i=j then 0 else B.toReal := by
    by_cases he : i = j
    · simp [q,he]
    · rw [ite_eq_right he]
      exact (hlt i j he).le
  let zeroIdx : Fin m := ⟨0,by omega⟩
  let oneIdx : Fin m := ⟨1,by omega⟩
  have hz : zeroIdx ≠ oneIdx := by
    intro he
    have hv := congrArg Fin.val he
    simp [zeroIdx,oneIdx] at hv
  have hstrictRow : (∑ j, (q zeroIdx j).toReal) <
      ∑ j, if zeroIdx=j then 0 else B.toReal :=
    Finset.sum_lt_sum (fun j _ => hlocal zeroIdx j)
      ⟨oneIdx,Finset.mem_univ _,by rw [ite_eq_right hz]; exact hlt zeroIdx oneIdx hz⟩
  have hstrict : (∑ i, ∑ j, (q i j).toReal) <
      ∑ i, ∑ j, if i=j then 0 else B.toReal :=
    Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum (fun j _ => hlocal i j))
      ⟨zeroIdx,Finset.mem_univ _,hstrictRow⟩
  rw [packingOrderedCount_sum] at hstrict
  exact (not_lt_of_ge hr) hstrict

include hp hP M in
/-- The exact finite-arity clause of Theorem 11.2.4, proved at arbitrary
measurable-base scope and with the diffusion hypothesis only on actual
finite branching. The separate general-limit and strict claims are not
included in this statement. -/
theorem DominationModel.packingBalanced_exact (hFull : GeneratedCompleteLiftFamily P p μ)
    (m : ℕ) (hm : 2 ≤ m) (hDiffuse : ∀ k : ℕ, 0 < k → EventAtomlessOn μ (positiveRankBlock L N k)) :
    (∃ y : Fin m → Y, ∀ i j, i ≠ j →
      overlapDistance (P (y i)) (P (y j)) = packingBalancedValue μ L N m) ∧
    ∀ y : Fin m → Y, ∃ i j, i ≠ j ∧ overlapDistance (P (y i)) (P (y j)) ≤ packingBalancedValue μ L N m := by
  exact ⟨M.packingBalanced_realized hp hP hFull m hm hDiffuse,fun y => M.packingBalanced_upper hp hP m hm y⟩

#print axioms DominationModel.packingBalanced_upper
#print axioms DominationModel.packingBalanced_exact
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000

variable {P : Y → Measure S} {p : S → X} {μ : Measure X} [IsFiniteMeasure μ]
variable {L U : Set X} {N : X → ℕ} (M : DominationModel P p μ L U N)

include M in
theorem balancedLayerOverlap_integral (m : ℕ) :
    balancedLayerOverlap μ L N m = ∫⁻ x, balancedFraction m (N x) ∂(μ.restrict L) := by
  rw [rankBlock_measure_sum μ M.measurableL M.measurableN M.positiveN,lintegral_sum_measure]
  apply tsum_congr
  intro k
  rw [setLIntegral_congr_fun (positiveRankBlock_measurable M.measurableL M.measurableN k)
    (g := fun _ => balancedFraction m (k+1)) (fun _ hx => by rw [hx.2]),setLIntegral_const,mul_comm]

include M in
theorem packingBalancedValue_integral {m : ℕ} (hm : 2 ≤ m) :
    packingBalancedValue μ L N m =
      (μ U + ∫⁻ x in L ∩ {x | 2 ≤ N x}, (1 - balancedFraction m (N x)) ∂μ).toReal := by
  let f (x : X) := balancedFraction m (N x)
  let G := L ∩ {x | 2 ≤ N x}
  have hf : Measurable f := (measurable_of_countable (f := balancedFraction m)).comp M.measurableN
  have hG : MeasurableSet G :=
    M.measurableL.inter (M.measurableN (Set.to_countable {n : ℕ | 2 ≤ n}).measurableSet)
  have he : (∫⁻ x, f x ∂(μ.restrict L)) + (∫⁻ x, (1-f x) ∂(μ.restrict L)) = μ L := by
    rw [← lintegral_add_left hf]
    calc
      _ = ∫⁻ _ : X, (1:ℝ≥0∞) ∂(μ.restrict L) := lintegral_congr_ae
        (M.positiveN.mono fun x hx => add_tsub_cancel_of_le (balancedFraction_bounds hm hx))
      _ = _ := by simp
  have heG : (∫⁻ x, (1-f x) ∂(μ.restrict L)) = ∫⁻ x in G, (1-f x) ∂μ := by
    let r := μ.restrict L
    have hs : r.restrict G = μ.restrict G := Measure.restrict_restrict_of_subset inter_subset_left
    have hz : ∫⁻ x, (1-f x) ∂(r.restrict Gᶜ) = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      have hp := ae_restrict_of_ae (s := Gᶜ) M.positiveN
      have hh := ae_restrict_of_ae (s := Gᶜ) (ae_restrict_mem M.measurableL (μ := μ))
      filter_upwards [hp,hh,ae_restrict_mem hG.compl (μ := r)] with x hx hLx hg
      have hN1 : N x = 1 := by
        have hsmall : ¬ 2 ≤ N x := fun hh => hg ⟨hLx,hh⟩
        omega
      simp [f,hN1,balancedFraction_rankOne hm]
    change (∫⁻ x, 1-f x ∂r) = _
    have he := Measure.restrict_add_restrict_compl (μ := r) hG
    calc
      _ = (∫⁻ x, 1-f x ∂(r.restrict G + r.restrict Gᶜ)) := congrArg (fun v : Measure X => ∫⁻ x, 1-f x ∂v) he.symm
      _ = _ := by rw [lintegral_add_measure,hz,add_zero,hs]
  have hTotal : μ L + μ U = μ univ := by
    have h := congrArg (fun v : Measure X => v univ) (Measure.restrict_add_restrict_compl (μ := μ) M.measurableL)
    simpa [M.complements,Measure.restrict_apply MeasurableSet.univ] using h
  have hfinit : (∫⁻ x, f x ∂(μ.restrict L)) ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top μ L) ((le_add_right (le_rfl : (∫⁻ x, f x ∂(μ.restrict L)) ≤ _)).trans_eq he)
  have hMass :
      (∫⁻ x, f x ∂(μ.restrict L)) + ((∫⁻ x in G, 1-f x ∂μ) + μ U) = μ univ := by
    rw [← add_assoc,← heG,he,hTotal]
  have hle : (∫⁻ x, f x ∂(μ.restrict L)) ≤ μ univ := (le_add_right le_rfl).trans_eq hMass
  unfold packingBalancedValue
  rw [balancedLayerOverlap_integral M,← ENNReal.toReal_sub_of_le hle (measure_ne_top μ univ),← hMass,
    ENNReal.add_sub_cancel_left hfinit,add_comm]

def PackingDistinctPair (m : ℕ) := {z : Fin m × Fin m // z.1 ≠ z.2}

def packingFiniteMinimum (P : Y → Measure S) (m : ℕ) (y : Fin m → Y) : ℝ :=
  ⨅ i : PackingDistinctPair m, overlapDistance (P (y i.1.1)) (P (y i.1.2))

def packingFinite (P : Y → Measure S) (m : ℕ) : ℝ :=
  ⨆ y : Fin m → Y, packingFiniteMinimum P m y

variable [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
variable (hp : Measurable p) (hP : ∀ y, (P y).map p = μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hP hFull M in
theorem DominationModel.packingFinite_formula {m : ℕ} (hm : 2 ≤ m)
    (hDiffuse : EventAtomlessOn μ (L ∩ {x | 2 ≤ N x})) :
    packingFinite P m =
      (μ U + ∫⁻ x in L ∩ {x | 2 ≤ N x}, (1 - balancedFraction m (N x)) ∂μ).toReal := by
  have h (k : ℕ) (hk : 0 < k) : EventAtomlessOn μ (positiveRankBlock L N k) :=
    hDiffuse.mono fun x hx => ⟨hx.1,by change 2 ≤ N x; rw [hx.2]; omega⟩
  obtain ⟨⟨z,hz⟩,hall⟩ := M.packingBalanced_exact hp hP hFull m hm h
  let z₀ : Fin m := ⟨0,by omega⟩
  let z₁ : Fin m := ⟨1,by omega⟩
  let : Nonempty (PackingDistinctPair m) := ⟨⟨(z₀,z₁),fun he => by
    have hv := congrArg Fin.val he
    simp [z₀,z₁] at hv⟩⟩
  have hbound (y : Fin m → Y) : packingFiniteMinimum P m y ≤ packingBalancedValue μ L N m := by
    obtain ⟨i,j,hij,hij'⟩ := hall y
    exact (ciInf_le ⟨0,fun _ ⟨i,hi⟩ => hi ▸ overlapDistance_nonneg _ _⟩
      (⟨(i,j),hij⟩ : PackingDistinctPair m)).trans hij'
  have hzmin : packingFiniteMinimum P m z = packingBalancedValue μ L N m := by
    apply le_antisymm (hbound _)
    exact le_ciInf fun i => (hz _ _ i.2).ge
  rw [← packingBalancedValue_integral M hm]
  unfold packingFinite
  exact le_antisymm (ciSup_le hbound)
    (hzmin.symm.trans_le (le_ciSup ⟨_,fun _ ⟨y,hy⟩ => hy ▸ hbound y⟩ z))

#print axioms packingBalancedValue_integral
#print axioms DominationModel.packingFinite_formula
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y I : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000

def MeasureCellPartition.pure (E : Set X) (hE : MeasurableSet E) [DecidableEq I] (a : I) :
    MeasureCellPartition E I where
  cells i := if i = a then E else ∅
  measurable i := by split; exact hE; exact MeasurableSet.empty
  disjoint := by
    intro i j hij
    change Disjoint (if i = a then E else ∅) (if j = a then E else ∅)
    by_cases hi : i = a
    · subst i
      simp [Ne.symm hij]
    · simp [hi]
  cover := by
    ext x
    simp only [mem_iUnion]
    refine ⟨fun ⟨i,h⟩ => ?_,fun h => ⟨a,by simpa using h⟩⟩
    by_cases he : i = a <;> simp [he] at h
    exact h

def MeasureCellPartition.merge {E F : Set X} (A : MeasureCellPartition E I)
    (B : MeasureCellPartition F I) (h : Disjoint E F) :
    MeasureCellPartition (E ∪ F) I where
  cells i := A.cells i ∪ B.cells i
  measurable i := (A.measurable i).union (B.measurable i)
  disjoint := by
    intro i j hne
    apply disjoint_left.mpr
    rintro x (hi|hi) (hj|hj)
    · exact disjoint_left.mp (A.disjoint hne) hi hj
    · exact disjoint_left.mp h (A.sub _ hi) (B.sub _ hj)
    · exact disjoint_left.mp h (A.sub _ hj) (B.sub _ hi)
    · exact disjoint_left.mp (B.disjoint hne) hi hj
  cover := by
    ext x
    have hEq : (⋃ i, A.cells i ∪ B.cells i) = (⋃ i, A.cells i) ∪ (⋃ i, B.cells i) := iUnion_union_distrib _ _
    rw [hEq,A.cover,B.cover]

theorem MeasureCellPartition.merge_overlap {E F : Set X}
    (A₁ A₂ : MeasureCellPartition E I) (B₁ B₂ : MeasureCellPartition F I) (h : Disjoint E F) :
    (⋃ i, ((A₁.merge B₁ h).cells i) ∩ ((A₂.merge B₂ h).cells i)) =
      (⋃ i, A₁.cells i ∩ A₂.cells i) ∪ (⋃ i, B₁.cells i ∩ B₂.cells i) := by
  ext x
  simp only [MeasureCellPartition.merge,mem_iUnion,mem_inter_iff,mem_union]
  constructor
  · rintro ⟨i,(h₁|h₁),(h₂|h₂)⟩
    · exact Or.inl ⟨i,h₁,h₂⟩
    · exact (disjoint_left.mp h (A₁.sub _ h₁) (B₂.sub _ h₂)).elim
    · exact (disjoint_left.mp h (A₂.sub _ h₂) (B₁.sub _ h₁)).elim
    · exact Or.inr ⟨i,h₁,h₂⟩
  · rintro (⟨i,h₁,h₂⟩|⟨i,h₁,h₂⟩)
    · exact ⟨i,Or.inl h₁,Or.inl h₂⟩
    · exact ⟨i,Or.inr h₁,Or.inr h₂⟩

def UniformWordTree.labelPartition {μ : Measure X} {E : Set X}
    [Fintype I] [Nonempty I] (A : UniformWordTree μ E I) (n : ℕ) : MeasureCellPartition E I :=
  ⟨A.labelEvent n,A.labelEvent_measurable n,A.labelEvent_disjoint n,A.labelEvent_cover n⟩

variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
variable {L U : Set X} {N : X → ℕ} (M : DominationModel P p μ L U N)

def diffusePackValue (μ : Measure X) (G U : Set X) (N : X → ℕ) : ℝ :=
  (μ U + ∫⁻ x in G, (1 - (N x : ℝ≥0∞)⁻¹) ∂μ).toReal

include hp hP hFull M in
theorem DominationModel.diffusePack_realized {G : Set X} (hG : MeasurableSet G) (hGL : G ⊆ L)
    (hDiffuse : EventAtomlessOn μ G) :
    ∃ y : ℕ → Y, ∀ i j, i ≠ j →
      overlapDistance (P (y i)) (P (y j)) = diffusePackValue μ G U N := by
  classical
  let K (k : ℕ) := positiveRankBlock L N k
  let B (k : ℕ) := K k ∩ G
  let C (k : ℕ) := K k \ G
  have hK (k : ℕ) : MeasurableSet (K k) := positiveRankBlock_measurable M.measurableL M.measurableN k
  have hB (k : ℕ) : MeasurableSet (B k) := (hK k).inter hG
  have hC (k : ℕ) : MeasurableSet (C k) := (hK k).diff hG
  have hDC (k : ℕ) : Disjoint (B k) (C k) := disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)
  have hBK (k : ℕ) : B k ∪ C k = K k := by exact inter_union_sdiff _ _
  let T (k : ℕ) := Classical.choice ((hDiffuse.mono (show B k ⊆ G from inter_subset_right)).uniform_word_tree
    (hB k) (Fin (k+1)))
  let Cross (k i : ℕ) : MeasureCellPartition (B k ∪ C k) (Fin (k+1)) :=
    (T k).labelPartition i |>.merge (.pure (C k) (hC k) 0) (hDC k)
  let A (k i : ℕ) : MeasureCellPartition (K k) (Fin (k+1)) :=
    ⟨(Cross k i).cells,(Cross k i).measurable,(Cross k i).disjoint,(Cross k i).cover.trans (hBK k)⟩
  have hA (k i j : ℕ) (hij : i ≠ j) :
      μ (⋃ a, (A k i).cells a ∩ (A k j).cells a) = μ (B k) / (k+1 : ℕ) + μ (C k) := by
    have hcast (i : ℕ) : (A k i).cells =
        ((T k).labelPartition i |>.merge (MeasureCellPartition.pure (C k) (hC k) 0) (hDC k)).cells := rfl
    simp_rw [hcast]
    rw [MeasureCellPartition.merge_overlap]
    let F := ⋃ a, (T k).labelEvent i a ∩ (T k).labelEvent j a
    let E := ⋃ a, (MeasureCellPartition.pure (C k) (hC k) (0 : Fin (k+1))).cells a ∩
      (MeasureCellPartition.pure (C k) (hC k) (0 : Fin (k+1))).cells a
    have he : E = C k := by simpa only [E,inter_self] using
      (MeasureCellPartition.pure (C k) (hC k) (0 : Fin (k+1))).cover
    change μ (F ∪ E) = _
    have hDis : Disjoint F (C k) := (hDC k).mono_left (iUnion_subset fun a =>
      inter_subset_left.trans ((T k).labelPartition i |>.sub a))
    rw [he,measure_union hDis (hC k)]
    have hf' : μ F = μ (B k)/(k+1 : ℕ) := by
      rcases lt_or_gt_of_ne hij with ht | ht
      · simpa [F,Fintype.card_fin] using (T k).coincidence_mass i j ht
      · simpa [F,Fintype.card_fin,inter_comm] using (T k).coincidence_mass j i ht
    rw [hf']
  obtain ⟨u,hu,huOverlap⟩ :=
    physical_rank_partition_overlap M.simplex hp M.measurableL M.measurableN M.positiveN A
  have addRows (i : ℕ) : ∃ y, P y = u i + M.diffuseRow i ∧
      (P y).restrict (p ⁻¹' L) = u i ∧ (P y).restrict (p ⁻¹' Lᶜ) = M.diffuseRow i :=
    domination_finitePartial_patch P hp μ hFull M.measurableL _ (hu i).1 (hu i).2 _
      (M.diffuseSpec i).1.1 ((M.diffuseSpec i).1.2.trans M.complements.symm)
  choose y he hy hy' using addRows
  let c := ∑' k, (μ (B k) / (k+1 : ℕ) + μ (C k))
  have hMeet (i j : ℕ) (hij : i ≠ j) : (P (y i) ⊓ P (y j)) univ = c := by
    have h0 : M.diffuseRow i ⊓ M.diffuseRow j = 0 :=
      packing_disjoint_rows_meet (M.diffuseMeasurable i)
        (M.diffuseDisjoint hij) (M.diffuseSpec i).2 (M.diffuseSpec j).2
    rw [finite_measure_cutOverlap _ _ (hp M.measurableL),hy,hy,← preimage_compl,hy',hy',h0]
    simp only [Measure.coe_zero,Pi.zero_apply,add_zero]
    exact (huOverlap i j).trans (tsum_congr fun k => hA k i j hij)
  let d := ∫⁻ x in G, (1-(N x : ℝ≥0∞)⁻¹) ∂μ
  have hGsplit : μ.restrict G = Measure.sum (fun k => μ.restrict (B k)) := by
    have he : (μ.restrict L).restrict G = μ.restrict G := Measure.restrict_restrict_of_subset hGL
    rw [← he,rankBlock_measure_sum μ M.measurableL M.measurableN M.positiveN,Measure.restrict_sum _ hG]
    exact congrArg Measure.sum (funext fun k => by rw [Measure.restrict_restrict hG,inter_comm])
  have hd : d = ∑' k, μ (B k) * (1-((k+1 : ℕ) : ℝ≥0∞)⁻¹) := by
    unfold d
    rw [hGsplit,lintegral_sum_measure]
    exact tsum_congr fun k => by
      rw [setLIntegral_congr_fun (hB k) (g := fun _ => (1-((k+1 : ℕ) : ℝ≥0∞)⁻¹))
        (fun x hx => by rw [hx.1.2]),setLIntegral_const,mul_comm]
  have hcd : c + d = μ L := by
    unfold c
    rw [hd,← ENNReal.tsum_add]
    have he (k : ℕ) :
        μ (B k) / (k+1 : ℕ) + μ (C k) + μ (B k) * (1-((k+1 : ℕ) : ℝ≥0∞)⁻¹) = μ (K k) := by
      rw [add_right_comm,ENNReal.div_eq_inv_mul,mul_comm (((k+1 : ℕ) : ℝ≥0∞)⁻¹),
        ← mul_add,add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.succ_pos k)),
        mul_one,← measure_union (hDC k) (hC k),hBK]
    simp_rw [he]
    have h := congrArg (fun u : Measure X => u univ)
      (rankBlock_measure_sum μ M.measurableL M.measurableN M.positiveN)
    simpa only [Measure.sum_apply _ MeasurableSet.univ,Measure.restrict_apply MeasurableSet.univ,univ_inter] using h.symm
  have hTotal : c + (μ U + d) = μ univ := by
    rw [add_comm (μ U),← add_assoc,hcd]
    have h := congrArg (fun v : Measure X => v univ) (Measure.restrict_add_restrict_compl (μ := μ) M.measurableL)
    simpa [M.complements,Measure.restrict_apply MeasurableSet.univ] using h
  have hc : c ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μ univ) (le_add_right le_rfl |>.trans_eq hTotal)
  have hle : c ≤ μ univ := (le_add_right le_rfl).trans_eq hTotal
  refine ⟨y,fun i j hij => ?_⟩
  rw [overlapDistance,hMeet i j hij,domination_liftMass P hp μ hP,← ENNReal.toReal_sub_of_le hle (measure_ne_top μ univ),
    ← hTotal,ENNReal.add_sub_cancel_left hc]
  rfl

#print axioms DominationModel.diffusePack_realized
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000

variable {P : Y → Measure S} {p : S → X} {μ : Measure X}
variable {L : Set X} {N : X → ℕ}

def PositiveSimplexNormalForm.localizeForPacking
    (z : PositiveSimplexNormalForm P p μ L (fun j => L ∩ {x | j < N x}))
    (hp : Measurable p) {A : Set X} (hA : MeasurableSet A) :
    PositiveSimplexNormalForm P p μ (L ∩ A) (fun j => (L ∩ A) ∩ {x | j < N x}) where
  carrier j := z.carrier j ∩ p ⁻¹' A
  measurableCarrier j := (z.measurableCarrier j).inter (hp hA)
  disjoint := fun _ _ h => (z.disjoint h).mono inter_subset_left inter_subset_left
  row j := (z.row j).restrict (p ⁻¹' A)
  generated j := (z.generated j).mono Measure.restrict_le_self
  supported j := by
    rw [Measure.restrict_apply ((z.measurableCarrier j).inter (hp hA)).compl]
    exact measure_mono_null (fun x h₁ h₂ => h₁.1 ⟨h₂,h₁.2⟩) (z.supported j)
  marginal j := by
    rw [← Measure.restrict_map hp hA,z.marginal,Measure.restrict_restrict hA]
    congr 1
    exact inter_left_comm A L _ ▸ (inter_assoc L A _).symm
  trace j E hE := by
    obtain ⟨F,hF,h⟩ := z.trace j E hE
    exact ⟨F,hF,ae_restrict_of_ae h⟩
  originalDomination y j := by
    rw [inter_comm,← Measure.restrict_restrict (hp hA)]
    exact Measure.restrict_mono subset_rfl (z.originalDomination y j)
  decompose ν hν := by
    rw [preimage_inter,inter_comm,← Measure.restrict_restrict (hp hA),z.decompose ν hν,
      Measure.restrict_sum _ (hp hA)]
    apply congrArg Measure.sum
    funext j
    rw [Measure.restrict_restrict (hp hA),inter_comm]

theorem atom_on_countably_stratified_rank {μ : Measure X} {A L : Set X} {N : X → ℕ}
    (hA : PositiveMeasureAtom μ A) (hAL : A ⊆ L) (hL : MeasurableSet L) (hN : Measurable N)
    (hpos : ∀ᵐ x ∂μ.restrict L, 0 < N x) :
    ∃ k : ℕ, ∀ᵐ x ∂μ.restrict A, N x = k+1 := by
  have hae : (⋃ k, positiveRankBlock L N k) =ᵐ[μ.restrict A] L :=
    ae_restrict_of_ae (positiveRankBlock_covers_ae μ hL hpos)
  have hOn : ∀ᵐ x ∂μ.restrict A, x ∈ ⋃ k, positiveRankBlock L N k := by
    filter_upwards [hae,ae_restrict_mem hA.1 (μ := μ)] with x hx hAx
    rw [hx]
    exact hAL hAx
  have ht : 0 < (μ.restrict A) (⋃ k, positiveRankBlock L N k) := by
    have he : (⋃ k, positiveRankBlock L N k) =ᵐ[μ.restrict A] (univ : Set X) :=
      hOn.mono fun _ he => propext ⟨fun _ => mem_univ _,fun _ => he⟩
    rw [measure_congr he,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact hA.2.1
  have hp₀ : ∃ k, 0 < (μ.restrict A) (positiveRankBlock L N k) := by
    by_contra h
    push Not at h
    have he : ∀ k, (μ.restrict A) (positiveRankBlock L N k) = 0 :=
      fun k => nonpos_iff_eq_zero.mp (h k)
    rw [measure_iUnion_null he] at ht
    exact lt_irrefl _ ht
  obtain ⟨k,hk⟩ := hp₀
  rw [Measure.restrict_apply (positiveRankBlock_measurable hL hN k)] at hk
  have hn := hA.2.2 (positiveRankBlock L N k ∩ A) inter_subset_right
    ((positiveRankBlock_measurable hL hN k).inter hA.1) hk
  refine ⟨k,(ae_restrict_iff' hA.1).mpr ?_⟩
  have he : ∀ᵐ x ∂μ, x ∉ A \ (positiveRankBlock L N k ∩ A) := by
    apply ae_iff.mpr
    have heq : {x | ¬ x ∉ A \ (positiveRankBlock L N k ∩ A)} =
        (A \ (positiveRankBlock L N k ∩ A)) := by ext x; simp
    rw [heq]
    exact hn
  exact he.mono (fun x hx hAx => by
    by_contra h
    exact hx ⟨hAx,fun hh => h hh.1.2⟩)

theorem measurable_ennreal_constant_on_atom {μ : Measure X} [IsFiniteMeasure μ]
    {A : Set X} (hA : PositiveMeasureAtom μ A) {f : X → ℝ≥0∞} (hf : Measurable f)
    (hle : ∀ᵐ x ∂μ.restrict A, f x ≤ 1) :
    ∃ c : ℝ≥0∞, c ≤ 1 ∧ f =ᵐ[μ.restrict A] fun _ => c := by
  let ν := (μ.restrict A).withDensity f
  have hv : ν ≤ μ.restrict A := (withDensity_mono hle).trans_eq withDensity_one
  let : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hv
  have hm : (μ.restrict A) univ = μ A := by simp
  let c := ν univ / μ A
  have hc : c ≤ 1 := by
    apply (ENNReal.div_le_iff_le_mul (Or.inl hA.2.1.ne') (Or.inl (measure_ne_top μ A))).mpr
    simpa [hm] using hv univ
  have he : (μ.restrict A).withDensity f = (μ.restrict A).withDensity (fun _ => c) := by
    exact (hA.ac_scalar (withDensity_absolutelyContinuous _ _)).trans (withDensity_const (μ := μ.restrict A) c).symm
  exact ⟨c,hc,(withDensity_eq_iff_of_sigmaFinite hf.aemeasurable measurable_const.aemeasurable).mp he⟩

#print axioms PositiveSimplexNormalForm.localizeForPacking
#print axioms atom_on_countably_stratified_rank
#print axioms measurable_ennreal_constant_on_atom
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ y, (P y).map p = μ)
variable {L U : Set X} {N : X → ℕ} (M : DominationModel P p μ L U N)

def cutPackingDistance (P : Y → Measure S) (p : S → X) (A : Set X) (y z : Y) : ℝ :=
  overlapDistance ((P y).restrict (p ⁻¹' A)) ((P z).restrict (p ⁻¹' A))

include hp hP M in
theorem DominationModel.packing_atom_coordinates {A : Set X}
    (hA : PositiveMeasureAtom μ A) (hAL : A ⊆ L) :
    ∃ (k : ℕ) (c : Y → Fin (k+1) → ℝ), (∀ y i, 0 ≤ c y i ∧ c y i ≤ 1) ∧ (∀ y, ∑ i, c y i = 1) ∧
      ∀ y z, cutPackingDistance P p A y z = (μ A).toReal * (1 - ∑ a, min (c y a) (c z a)) := by
  classical
  obtain ⟨k,hk⟩ := atom_on_countably_stratified_rank hA hAL M.measurableL M.measurableN M.positiveN
  let z : PositiveSimplexNormalForm P p μ A (fun j => A ∩ {x | j < N x}) :=
    (inter_eq_right.mpr hAL) ▸ M.simplex.localizeForPacking hp hA.1
  choose f hf he using fun y => simplexWeightLift_represents_original z hp hA.1 M.measurableN hP y
  have hle (y : Y) (j : ℕ) : f y j ≤ᵐ[μ.restrict A] 1 :=
    ((hf y).2.2.mono fun x hx => (ENNReal.le_tsum j).trans_eq hx)
  choose b hb hbe using fun (y : Y) (j : ℕ) =>
    measurable_ennreal_constant_on_atom hA ((hf y).1 j) (hle y j)
  let c (y : Y) (a : Fin (k+1)) := (b y a.val).toReal
  let r := μ.restrict A
  let : (ae r).NeBot := ae_neBot.mpr (fun h => hA.2.1.ne'
    (by simpa [r] using congrArg (fun u : Measure X => u univ) h))
  have hto (y : Y) (a : ℕ) : b y a ≠ ∞ := ne_top_of_le_ne_top (by simp) (hb y a)
  have hBRow (y : Y) : ∑' a, b y a = 1 := by
    obtain ⟨x,hx,hs⟩ := (((ae_all_iff.mpr (fun j => hbe y j)).and (hf y).2.2).exists)
    simpa only [hx] using hs
  have hBZero (y : Y) (j : ℕ) (hj : ¬ j < k+1) : b y j = 0 := by
    obtain ⟨x,hx,hxr⟩ := (((hbe y j).and hk).exists)
    exact hx.symm.trans ((hf y).2.1 x j (hxr.symm ▸ hj))
  have hBR (y : Y) : (∑ a : Fin (k+1), b y a.val) = 1 := by
    have hh : (∑' j : ℕ, b y j) = ∑ j ∈ Finset.range (k+1), b y j :=
      tsum_eq_sum (fun j hj => hBZero y j (fun h => hj (Finset.mem_range.mpr h)))
    rw [Fin.sum_univ_eq_sum_range (b y) (k+1),← hh,hBRow]
  refine ⟨k,c,fun y a => ⟨ENNReal.toReal_nonneg,
    (ENNReal.toReal_le_toReal (hto y a) (by simp)).mpr (hb y a)⟩,
    fun y => by unfold c; rw [← ENNReal.toReal_sum (fun (a : Fin (k+1)) _ => hto y a),hBR]; simp,?_⟩
  intro y w
  have hM : ((P y).restrict (p ⁻¹' A)) univ = μ A := by
    rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,
      ← Measure.restrict_map hp hA.1,hP,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have hh :
      (((P y).restrict (p ⁻¹' A)) ⊓ ((P w).restrict (p ⁻¹' A))) univ =
        μ A * ∑ a : Fin (k+1), min (b y a.val) (b w a.val) := by
    rw [← he y,← he w,simplexWeightLift_pairOverlap z hp hA.1 M.measurableN (hf y) (hf w)]
    have hv : ∀ᵐ x ∂μ.restrict A, ∀ a, f y a x = b y a ∧ f w a x = b w a :=
      ae_all_iff.mpr (fun a => (hbe y a).and (hbe w a))
    have hmin (x : X) (hx : ∀ a, f y a x = b y a ∧ f w a x = b w a) :
        (∑' a, min (f y a x) (f w a x)) = ∑ a : Fin (k+1), min (b y a.val) (b w a.val) := by
      simp_rw [(hx _).1,(hx _).2]
      rw [Fin.sum_univ_eq_sum_range (fun a => min (b y a) (b w a)) (k+1)]
      exact tsum_eq_sum (fun j hj => by simp [hBZero y j (fun h => hj (Finset.mem_range.mpr h))])
    rw [lintegral_congr_ae (hv.mono hmin),setLIntegral_const,mul_comm]
  unfold cutPackingDistance overlapDistance
  rw [hM,hh,ENNReal.toReal_mul,ENNReal.toReal_sum
    (fun (a : Fin (k+1)) _ => ne_top_of_le_ne_top (hto y a) (min_le_left _ _))]
  simp_rw [ENNReal.toReal_min (hto y _) (hto w _)]
  unfold c
  ring

theorem packing_finite_codes {I : Type*} [Finite I] {f : Y → I → ℝ}
    (hf : ∀ y i, 0 ≤ f y i ∧ f y i ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (code : Y → Fin m), ∀ y z, code y = code z → ∀ a, |f y a - f z a| ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / ε)
  have hn' : 1 < (n : ℝ)*ε := (div_lt_iff₀ hε).mp hn
  have hnp : 0 < (n : ℝ) := by nlinarith
  let bucket (y : Y) (a : I) : Fin (n+1) :=
    ⟨⌊(n : ℝ)*f y a⌋₊,Nat.lt_succ_of_le
      ((Nat.floor_le_floor (mul_le_of_le_one_right hnp.le (hf y a).2)).trans_eq (Nat.floor_natCast _))⟩
  obtain ⟨m,⟨e⟩⟩ := Finite.exists_equiv_fin (I → Fin (n+1))
  refine ⟨m,fun y => e (bucket y),fun y z h a => ?_⟩
  have hh := congrArg (fun b : I → Fin (n+1) => (b a).val) (e.injective h)
  change ⌊(n : ℝ)*f y a⌋₊ = ⌊(n : ℝ)*f z a⌋₊ at hh
  have hy := Nat.floor_le (mul_nonneg hnp.le (hf y a).1)
  have hz := Nat.floor_le (mul_nonneg hnp.le (hf z a).1)
  have hy' := Nat.lt_floor_add_one ((n : ℝ)*f y a)
  have hz' := Nat.lt_floor_add_one ((n : ℝ)*f z a)
  rw [hh] at hy hy'
  apply abs_le.mpr
  constructor
  · by_contra hb
    have hq : (n : ℝ)*(f y a-f z a) < (n : ℝ)*(-ε) := mul_lt_mul_of_pos_left (lt_of_not_ge hb) hnp
    nlinarith only [hq,hn',hy,hz']
  · by_contra hb
    have hq : (n : ℝ)*ε < (n : ℝ)*(f y a-f z a) := mul_lt_mul_of_pos_left (lt_of_not_ge hb) hnp
    nlinarith only [hq,hn',hz,hy']

include hp hP M in
theorem DominationModel.packing_atom_finite_code {A : Set X}
    (hA : PositiveMeasureAtom μ A) (hAL : A ⊆ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (code : Y → Fin m), ∀ y z, code y = code z → cutPackingDistance P p A y z ≤ ε := by
  obtain ⟨k,c,hc,hs,hd⟩ := M.packing_atom_coordinates hp hP hA hAL
  let e := ε / ((μ A).toReal * (k+1 : ℕ) + 1)
  have hμ : 0 ≤ (μ A).toReal := ENNReal.toReal_nonneg
  have hep : 0 < e := by unfold e; positivity
  obtain ⟨m,code,hcode⟩ := packing_finite_codes hc hep
  refine ⟨m,code,fun y z heq => ?_⟩
  have hSum : (1 - ∑ a, min (c y a) (c z a)) ≤ (k+1 : ℕ) * e := by
    rw [← hs y,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _a : Fin (k+1), e := Finset.sum_le_sum (fun a _ => by
        have he := (abs_le.mp (hcode y z heq a)).2
        rcases le_total (c y a) (c z a) with h | h
        · rw [min_eq_left h,sub_self]; exact hep.le
        · rwa [min_eq_right h])
      _ = _ := by simp [nsmul_eq_mul]
  rw [hd]
  apply (mul_le_mul_of_nonneg_left hSum hμ).trans
  let d := (μ A).toReal * (k+1 : ℕ)
  have hd0 : 0 ≤ d := by unfold d; positivity
  have hd1 : 0 < d + 1 := by linarith
  have hEq : d * e ≤ ε := by
    unfold e
    change d * (ε/(d+1)) ≤ ε
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hd1).mpr (by nlinarith only [hε.le])
  simpa only [← mul_assoc] using hEq

#print axioms DominationModel.packing_atom_coordinates
#print axioms DominationModel.packing_atom_finite_code
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal BigOperators
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000

variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ y, (P y).map p = μ)

include hp in
theorem cutPackingDistance_disjoint {A B : Set X} (hA : MeasurableSet A) (_hB : MeasurableSet B)
    (hd : Disjoint A B) (y z : Y) :
    cutPackingDistance P p (A ∪ B) y z = cutPackingDistance P p A y z + cutPackingDistance P p B y z := by
  have ha : A ∩ (A ∪ B) = A := inter_eq_left.mpr subset_union_left
  have hb : Aᶜ ∩ (A ∪ B) = B := by
    ext x
    simp only [mem_inter_iff,mem_compl_iff,mem_union]
    exact ⟨fun ⟨h,h'⟩ => h'.resolve_left h,fun h => ⟨fun hx => disjoint_left.mp hd hx h,Or.inr h⟩⟩
  unfold cutPackingDistance
  rw [overlapDistance_cut_add _ _ (hp hA),← preimage_compl]
  simp_rw [Measure.restrict_restrict (hp hA),Measure.restrict_restrict (hp hA.compl),
    ← preimage_inter,ha,hb]

include hp in
theorem cutPackingDistance_decompose {D A : Set X} (hD : MeasurableSet D) (hA : MeasurableSet A)
    (hDA : D ⊆ A) (y z : Y) :
    cutPackingDistance P p A y z = cutPackingDistance P p D y z +
      cutPackingDistance P p (A \ D) y z := by
  have hEq : D ∪ (A \ D) = A := union_sdiff_cancel hDA
  exact (congrArg (fun B => cutPackingDistance P p B y z) hEq).symm.trans
    (cutPackingDistance_disjoint hp hD (hA.diff hD) (disjoint_left.mpr fun _ hx hy => hy.2 hx) y z)

include hp hP in
theorem cutPackingDistance_le_base {A : Set X} (hA : MeasurableSet A) (y z : Y) :
    cutPackingDistance P p A y z ≤ (μ A).toReal := by
  apply (overlapDistance_le_mass _ _).trans_eq
  rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,← Measure.restrict_map hp hA,
    hP,Measure.restrict_apply MeasurableSet.univ,univ_inter]

include hp in
theorem cutPackingDistance_initial_union (A : ℕ → Set X) (hA : ∀ j, MeasurableSet (A j))
    (hd : Pairwise (Function.onFun Disjoint A)) (n : ℕ) (y z : Y) :
    cutPackingDistance P p (⋃ i : Fin n, A i.val) y z =
      ∑ i : Fin n, cutPackingDistance P p (A i.val) y z := by
  induction n with
  | zero => simp [cutPackingDistance,overlapDistance]
  | succ n ih =>
    have hEq : (⋃ i : Fin (n+1), A i.val) = (⋃ i : Fin n, A i.val) ∪ A n := by
      ext x
      simp only [mem_iUnion,mem_union]
      constructor
      · rintro ⟨i,hi⟩
        by_cases h : i.val < n
        · exact Or.inl ⟨⟨i.val,h⟩,hi⟩
        · have h' : i.val = n := by have H := i.isLt; omega
          exact Or.inr (by rwa [← h'])
      · rintro (⟨i,hi⟩|hi)
        · exact ⟨i.castSucc,hi⟩
        · exact ⟨Fin.last n,hi⟩
    have hdis : Disjoint (⋃ i : Fin n, A i.val) (A n) := disjoint_left.mpr (fun _ hx hy => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact disjoint_left.mp (hd i.isLt.ne) hi hy)
    rw [hEq,cutPackingDistance_disjoint hp (MeasurableSet.iUnion (fun _ => hA _)) (hA n) hdis,ih]
    exact (Fin.sum_univ_castSucc (fun i : Fin (n+1) => cutPackingDistance P p (A i.val) y z)).symm

variable {L U : Set X} {N : X → ℕ} (M : DominationModel P p μ L U N)
include hp hP M in
theorem DominationModel.packing_atoms_finite_code (A : ℕ → Set X)
    (hA : ∀ i, A i = ∅ ∨ PositiveMeasureAtom μ (A i)) (hAL : ∀ i, A i ⊆ L)
    (hd : Pairwise (Function.onFun Disjoint A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (code : Y → Fin m), ∀ y z, code y = code z →
      cutPackingDistance P p (⋃ i, A i) y z ≤ ε := by
  classical
  let W := ⋃ i, A i
  let Wn (n : ℕ) := ⋃ i : Fin n, A i.val
  have ham (i : ℕ) : MeasurableSet (A i) := (hA i).elim
    (fun h => h.symm ▸ MeasurableSet.empty) (fun h => h.1)
  have hW : MeasurableSet W := MeasurableSet.iUnion ham
  have hWn (n : ℕ) : MeasurableSet (Wn n) := MeasurableSet.iUnion fun i => ham i.val
  have hmono : Monotone Wn := by
    intro m n hmn x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨i.val,i.isLt.trans_le hmn⟩,hi⟩
  have hsub (n : ℕ) : Wn n ⊆ W := iUnion_subset fun i => subset_iUnion A i.val
  have hx : (⋃ n, Wn n) = W := by
    refine subset_antisymm (iUnion_subset hsub) ?_
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n+1,mem_iUnion.mpr ⟨Fin.last n,hn⟩⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hx] at hlim
  have hlim' := (ENNReal.tendsto_toReal (measure_ne_top μ W)).comp hlim
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim').1 _ (sub_lt_self _ (half_pos hε)))
  have hsmall : (μ (W \ Wn n)).toReal ≤ ε/2 := by
    rw [measure_sdiff (hsub n) (hWn n).nullMeasurableSet (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono (hsub n)) (measure_ne_top _ _)]
    have hp := hn n le_rfl
    change (μ W).toReal - ε / 2 < (μ (Wn n)).toReal at hp
    linarith
  let e := ε / (2 * (n+1 : ℕ))
  have hep : 0 < e := by unfold e; positivity
  have each (i : Fin n) : ∃ (m : ℕ) (q : Y → Fin m), ∀ y z, q y = q z →
        cutPackingDistance P p (A i.val) y z ≤ e := by
    rcases hA i.val with h | h
    · refine ⟨1,fun _ => 0,fun _ _ _ => ?_⟩
      simpa [cutPackingDistance,h,overlapDistance] using hep.le
    · exact M.packing_atom_finite_code hp hP h (hAL _) hep
  choose sizes codes hs using each
  let e₀ := Fintype.equivFin ((i : Fin n) → Fin (sizes i))
  refine ⟨_,fun y => e₀ (fun i => codes i y),fun y z h => ?_⟩
  have ht (i : Fin n) : cutPackingDistance P p (A i.val) y z ≤ e :=
    hs i y z (congrFun (e₀.injective h) i)
  have hsum : (∑ i : Fin n, cutPackingDistance P p (A i.val) y z) ≤ ε/2 := by
    apply (Finset.sum_le_sum (fun i _ => ht i)).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold e
    have hden : 0 < (2:ℝ) * (n+1 : ℕ) := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    push_cast
    nlinarith only [hε.le]
  change cutPackingDistance P p W y z ≤ ε
  rw [cutPackingDistance_decompose hp (hWn n) hW (hsub n),cutPackingDistance_initial_union hp A ham hd]
  exact (add_le_add hsum ((cutPackingDistance_le_base hp hP (hW.diff (hWn n)) y z).trans hsmall)).trans_eq
    (by linarith)

#print axioms DominationModel.packing_atoms_finite_code
end
end InvariantsAndUniversality.MeasureGeometry
