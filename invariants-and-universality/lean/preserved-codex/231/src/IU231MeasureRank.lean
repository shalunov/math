import IUPrimeExtensionBorelRanks
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.GDelta.MetrizableSpace

/-! Least-Supports.tex, Reading fixed-marginal laws and lines 596–599.
Starting from the open-set conclusion of Portmanteau, use finite partial
unions and intermediate rational bounds, then complement for the dual.
This generalizes the partial-union argument of IU743HaarRank to laws on
an arbitrary Polish space. -/

open Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped Classical ENNReal
open InvariantsUniversality.PrimeExtension

namespace InvariantsUniversality.Resampling
noncomputable section

variable {Y : Type*} {α : Ordinal.{0}} {B D : Set Y}

section Additive
variable [TopologicalSpace Y] [PolishSpace Y]

omit [PolishSpace Y] in
private theorem sigma_low_open (hB : PrimeSigma α B) (h : ¬ 1 < α) : IsOpen B := by
  cases hB with
  | openSet _ _ ho => exact ho
  | countableUnion _ _ _ hb hl _ => exact (h ((hb 0).trans_lt (hl 0))).elim

private theorem sigma_present (hB : PrimeSigma α B) (h : 1 < α) :
    ∃ (b : ℕ → Ordinal.{0}) (S : ℕ → Set Y), (∀ n, 1 ≤ b n) ∧
      (∀ n, b n < α) ∧ (∀ n, PrimeSigma (b n) (S n)) ∧ B = ⋃ n, (S n)ᶜ := by
  cases hB with
  | countableUnion _ b S hb hl hS => exact ⟨b,S,hb,hl,hS,rfl⟩
  | openSet _ S ho =>
    obtain ⟨U,hU,hu⟩ := ho.isClosed_compl.isGδ.eq_iInter_nat
    refine ⟨fun _ => 1,U,fun _ => le_rfl,fun _ => h,
      fun i => .openSet 1 (U i) (hU i),?_⟩
    simpa only [compl_compl,compl_iInter] using congrArg (fun s => sᶜ) hu

private theorem sigma_union (h : PrimeSigma α B) (k : PrimeSigma α D) :
    PrimeSigma α (B ∪ D) := by
  by_cases ha : 1 < α
  · obtain ⟨b,S,hb,bl,hS,rfl⟩ := sigma_present h ha
    obtain ⟨c,T,hc,cl,hT,rfl⟩ := sigma_present k ha
    obtain ⟨e,he⟩ := exists_surjective_nat (ℕ ⊕ ℕ)
    let d := Sum.elim b c
    let A := Sum.elim S T
    have hd : ∀ i, 1 ≤ d i := by rintro (i|i); exact hb i; exact hc i
    have dl : ∀ i, d i < α := by rintro (i|i); exact bl i; exact cl i
    have hh : ∀ i, PrimeSigma (d i) (A i) := by rintro (i|i); exact hS i; exact hT i
    have eq : (⋃ i, (S i)ᶜ) ∪ (⋃ i, (T i)ᶜ) = ⋃ n, (A (e n))ᶜ := by
      ext p
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro (⟨i,hi⟩|⟨i,hi⟩)
        · obtain ⟨n,hn⟩ := he (.inl i)
          exact ⟨n,by rw [hn]; exact hi⟩
        · obtain ⟨n,hn⟩ := he (.inr i)
          exact ⟨n,by rw [hn]; exact hi⟩
      · rintro ⟨n,hn⟩
        cases heq : e n with
        | inl i => rw [heq] at hn; exact Or.inl ⟨i,hn⟩
        | inr i => rw [heq] at hn; exact Or.inr ⟨i,hn⟩
    rw [eq]
    exact .countableUnion α (fun n => d (e n)) (fun n => A (e n)) (fun _ => hd _)
      (fun _ => dl _) (fun _ => hh _)
  · exact .openSet α _ ((sigma_low_open h ha).union (sigma_low_open k ha))

private theorem sigma_inter (h : PrimeSigma α B) (k : PrimeSigma α D) :
    PrimeSigma α (B ∩ D) := by
  by_cases ha : 1 < α
  · obtain ⟨b,S,hb,bl,hS,rfl⟩ := sigma_present h ha
    obtain ⟨c,T,hc,cl,hT,rfl⟩ := sigma_present k ha
    obtain ⟨e,he⟩ := exists_surjective_nat (ℕ × ℕ)
    have eq : (⋃ i,(S i)ᶜ) ∩ (⋃ j,(T j)ᶜ) = ⋃ n,(S (e n).1 ∪ T (e n).2)ᶜ := by
      ext p
      simp only [compl_union,mem_inter_iff,mem_iUnion]
      constructor
      · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
        obtain ⟨n,hn⟩ := he (i,j)
        exact ⟨n,by rw [hn]; exact ⟨hi,hj⟩⟩
      · rintro ⟨n,hn,hm⟩
        exact ⟨⟨_,hn⟩,⟨_,hm⟩⟩
    rw [eq]
    exact .countableUnion α (fun n => max (b (e n).1) (c (e n).2))
      (fun n => S (e n).1 ∪ T (e n).2)
      (fun _ => (hb _).trans (le_max_left _ _))
      (fun _ => max_lt (bl _) (cl _))
      (fun n => sigma_union ((hS _).mono (le_max_left _ _)) ((hT _).mono (le_max_right _ _)))
  · exact .openSet α _ ((sigma_low_open h ha).inter (sigma_low_open k ha))

end Additive

private def prefixUnion (A : ℕ → Set Y) : ℕ → Set Y
  | 0 => A 0
  | n+1 => prefixUnion A n ∪ A (n+1)

variable [MeasurableSpace Y] (ν : Cantor → Measure Y) [∀ a, IsProbabilityMeasure (ν a)]

private theorem more_prefixes (A : ℕ → Set Y) (q : ℝ) :
    {a | q < (ν a).real (⋃ i, A i)} = ⋃ n, {a | q < (ν a).real (prefixUnion A n)} := by
  have mon : Monotone (prefixUnion A) :=
    monotone_nat_of_le_succ fun _ => subset_union_left
  have eq : (⋃ i,A i) = ⋃ n,prefixUnion A n := by
    apply Subset.antisymm
    · apply iUnion_subset
      intro i
      apply Subset.trans _ (subset_iUnion (prefixUnion A) i)
      cases i
      · exact Subset.rfl
      · exact subset_union_right
    · apply iUnion_subset
      intro n
      induction n with
      | zero => exact subset_iUnion A 0
      | succ n ih => exact union_subset ih (subset_iUnion A _)
  rw [eq]
  ext t
  simp only [mem_ofPred_eq,mem_iUnion]
  have lim := tendsto_measure_iUnion_atTop (μ := ν t) mon
  have hr := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim
  constructor
  · intro hq
    exact (hr.eventually (lt_mem_nhds hq)).exists
  · rintro ⟨n,hn⟩
    exact hn.trans_le (measureReal_mono (subset_iUnion (prefixUnion A) n))

private theorem law_compl (m : MeasurableSet B) (t : Cantor) :
    (ν t).real B + (ν t).real Bᶜ = 1 := by
  rw [measureReal_add_measureReal_compl m,probReal_univ]

variable [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y]
  (hop : ∀ U : Set Y, IsOpen U → ∀ q : ℝ, IsOpen {a | q < (ν a).real U})

include hop

/-- Strict lower probability bounds preserve each additive rank. -/
theorem laws_more_rank (hB : PrimeSigma α B) (q : ℝ) :
    PrimeSigma α {a | q < (ν a).real B} := by
  induction α using WellFoundedLT.induction generalizing B q with
  | ind α ih =>
    cases hB with
    | openSet _ _ h => exact .openSet _ _ (hop _ h q)
    | countableUnion _ b A hb bl hA =>
      let U := prefixUnion (fun n => (A n)ᶜ)
      have low : ∀ n, ∃ c, 1 ≤ c ∧ c < α ∧ PrimeSigma c (U n)ᶜ := by
        intro n
        induction n with
        | zero =>
          refine ⟨b 0,hb 0,bl 0,?_⟩
          simpa only [U,prefixUnion,compl_compl] using hA 0
        | succ n hn =>
          obtain ⟨c,hc,cl,hC⟩ := hn
          refine ⟨max c (b (n+1)),hc.trans (le_max_left _ _),max_lt cl (bl _),?_⟩
          change PrimeSigma _ (U n ∪ (A (n+1))ᶜ)ᶜ
          rw [compl_union,compl_compl]
          exact sigma_inter (hC.mono (le_max_left _ _)) ((hA _).mono (le_max_right _ _))
      choose c hc cl hcU using low
      let R := {r : ℚ // (r : ℝ) < 1-q}
      obtain ⟨r,_,hr⟩ := exists_rat_btwn (sub_lt_self (1-q) zero_lt_one)
      let _ : Nonempty R := ⟨⟨r,hr⟩⟩
      obtain ⟨e,he⟩ := exists_surjective_nat (ℕ × R)
      let V (n : ℕ) (r : R) := {a | (r.val : ℝ) < (ν a).real (U n)ᶜ}
      have eq : (⋃ i,{a | q < (ν a).real (U i)}) = ⋃ j,(V (e j).1 (e j).2)ᶜ := by
        ext t
        simp only [mem_iUnion]
        have m (n : ℕ) := law_compl ν (hcU n).measurableSet.of_compl t
        constructor
        · rintro ⟨i,hi⟩
          change q < (ν t).real (U i) at hi
          have hlt : (ν t).real (U i)ᶜ < 1-q := by linarith [m i]
          obtain ⟨p,hp,hpq⟩ := exists_rat_btwn hlt
          obtain ⟨j,hj⟩ := he (i,⟨p,hpq⟩)
          refine ⟨j,?_⟩
          rw [hj]
          exact not_lt.mpr hp.le
        · rintro ⟨j,hj⟩
          let i := (e j).1
          let p := (e j).2
          change ¬ (p.val : ℝ) < (ν t).real (U i)ᶜ at hj
          have hlt : (ν t).real (U i)ᶜ < 1-q := (le_of_not_gt hj).trans_lt p.property
          refine ⟨i,?_⟩
          change q < (ν t).real (U i)
          linarith [m i]
      rw [more_prefixes]
      change PrimeSigma α (⋃ i,{a | q < (ν a).real (U i)})
      rw [eq]
      exact PrimeSigma.countableUnion α (fun j => c (e j).1)
        (fun j => V (e j).1 (e j).2) (fun _ => hc _) (fun _ => cl _)
        (fun j => ih _ (cl _) (hcU (e j).1) _)

/-- Weak lower bounds preserve the corresponding multiplicative rank. -/
theorem laws_at_least_rank (hB : PrimePi α B) (q : ℝ) :
    PrimePi α {a | q ≤ (ν a).real B} := by
  have eq : {a | q ≤ (ν a).real B}ᶜ = {a | 1-q < (ν a).real Bᶜ} := by
    ext t
    change (¬ q ≤ (ν t).real B) ↔ 1-q < (ν t).real Bᶜ
    rw [not_le]
    constructor <;> intro h <;> linarith [law_compl ν hB.measurableSet t]
  rw [PrimePi,eq]
  exact laws_more_rank ν hop hB _

end

#check laws_more_rank
#check laws_at_least_rank
#print axioms laws_more_rank
#print axioms laws_at_least_rank

end InvariantsUniversality.Resampling
