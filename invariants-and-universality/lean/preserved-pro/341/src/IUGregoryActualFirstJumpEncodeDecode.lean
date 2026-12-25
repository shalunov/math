import IUGregoryActualFirstJumpNormalization
import IUGregoryActualPrintedInjectiveNecessity

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open InvariantsUniversality.OpenJoining1042.GuardedTrees (firstNat firstNat_spec firstNat_eq_iff)
open scoped Classical

noncomputable def firstJumpEncode (q : ValueList) : InjectiveFirstJumpList :=
  ⟨normalizedOriginal q,normalizedOriginal_injective_rows q⟩

theorem firstJumpEncode_measurable : Measurable firstJumpEncode :=
  normalizedOriginal_measurable.subtype_mk

def originalUnTag (x : Cantor) : Cantor := fun k => x (k+1)

theorem originalUnTag_tag (x : Cantor) : originalUnTag (originalValueTag x) = x := rfl

theorem originalUnTag_measurable : Measurable originalUnTag :=
  measurable_pi_iff.mpr fun k => measurable_pi_apply (k+1)

private def originalMark (x : ValueList) (i : ℕ) : Prop := x i 0 = true

private theorem originalMark_borel (i : ℕ) : MeasurableSet {x | originalMark x i} :=
  (measurableSet_singleton true).preimage
    ((measurable_pi_apply 0 : Measurable (fun c : Cantor=>c 0)).comp
      (measurable_pi_apply i : Measurable (fun x : ValueList=>x i)))

private theorem originalFirstMark_measurable :
    Measurable (fun x : ValueList => firstNat (originalMark x)) := by
  refine measurable_to_countable' fun j => ?_
  let M (i : ℕ) : Set ValueList := {x | originalMark x i}
  let K : Set ValueList := ⋂ k : ℕ,(M k)ᶜ
  let L : Set ValueList := ⋂ k : ℕ,{x | k < j → ¬ originalMark x k}
  have ml : MeasurableSet L := by
    refine MeasurableSet.iInter fun k => ?_
    by_cases h : k < j
    · simp only [h,true_implies]
      exact (originalMark_borel k).compl
    · simp [h]
  have e : {x : ValueList | firstNat (originalMark x) = j} =
      (M j ∩ L) ∪ (K ∩ {x | j=0}) := by
    ext x
    simp only [mem_ofPred_eq,mem_union,mem_inter_iff,mem_iInter,mem_compl_iff,M,K,L,
      firstNat_eq_iff]
  change MeasurableSet {x : ValueList | firstNat (originalMark x) = j}
  rw [e]
  exact ((originalMark_borel j).inter ml).union
    ((MeasurableSet.iInter fun k => (originalMark_borel k).compl).inter (MeasurableSet.const _))

/-- Read the original labels on any enumeration of an encoded
range. A tagged row supplies itself; a pad is replaced by the
first actually present tagged row. No decoder is required to be
an injective inverse on all ambient, unencoded sequences. -/
noncomputable def firstJumpDecode (p : ValueList) : ValueList :=
  fun i => originalUnTag (p (if originalMark p i then i else firstNat (originalMark p)))

theorem firstJumpDecode_measurable : Measurable firstJumpDecode := by
  refine measurable_pi_iff.mpr fun i => ?_
  have mx : Measurable (fun p : ValueList => if originalMark p i then i else firstNat (originalMark p)) :=
    Measurable.ite (originalMark_borel i) measurable_const originalFirstMark_measurable
  have read : Measurable (fun p : ValueList × ℕ => p.1 p.2) :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  exact originalUnTag_measurable.comp (read.comp (measurable_id.prodMk mx))

theorem firstJumpDecode_range_of_encoded_range (p q : ValueList)
    (hp : range p = range (normalizedOriginal q)) : range (firstJumpDecode p) = range q := by
  rw [normalizedOriginal_range] at hp
  have has (i : ℕ) : ∃ j, p j = originalValueTag (q i) := by
    have h : originalValueTag (q i) ∈ range p := hp.symm ▸
      (show originalValueTag (q i) ∈ _ from Or.inr ⟨q i,mem_range_self i,rfl⟩)
    exact h
  have marked : ∃ j, originalMark p j := by
    obtain ⟨j,e⟩ := has 0
    exact ⟨j,congrFun e 0⟩
  have atMark (j : ℕ) (hj : originalMark p j) : originalUnTag (p j) ∈ range q := by
    have mem : p j ∈ range originalPad ∪ originalValueTag '' range q := hp ▸ mem_range_self j
    rcases mem with ⟨k,hk⟩ | ⟨x,hx,he⟩
    · have c : false = true := (congrFun hk 0).trans hj
      exact (Bool.false_ne_true c).elim
    · simpa only [← he,originalUnTag_tag] using hx
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨i,rfl⟩
    by_cases hi : originalMark p i
    · simpa only [firstJumpDecode,hi,ite_true] using atMark i hi
    · simpa only [firstJumpDecode,hi,ite_false] using
        atMark _ (firstNat_spec marked)
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j,e⟩ := has i
    refine ⟨j,?_⟩
    have mj : originalMark p j := congrFun e 0
    rw [firstJumpDecode,ite_eq_left mj,e,originalUnTag_tag]

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.firstJumpEncode_measurable
#print axioms InvariantsUniversality.GregoryFragment.firstJumpDecode_measurable
#print axioms InvariantsUniversality.GregoryFragment.firstJumpDecode_range_of_encoded_range
