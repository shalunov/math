import IUGregoryActualCanonicalThreeColumnWordBank
import IUGregoryActualFirstJumpNormalization
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Tauto

namespace InvariantsUniversality.GregoryFragment
open Set Function Filter Topology MeasureTheory
open InvariantsUniversality.GregoryPairs
open scoped Classical Topology

private def fairMark : Cantor := fun _ => false
private def fairSymbols (q : ValueList) : Set Cantor := insert fairMark (originalValueTag '' range q)

private theorem fairTag_ne_mark (a : Cantor) : originalValueTag a ≠ fairMark := by
  intro e
  have he : true = false := congrFun e 0
  cases he

private theorem fairSymbols_subset_iff (q r : ValueList) :
    fairSymbols q ⊆ fairSymbols r ↔ range q ⊆ range r := by
  constructor
  · intro h a ha
    have hit := h (Set.mem_insert_of_mem _ ⟨a,ha,rfl⟩)
    rcases Set.mem_insert_iff.mp hit with e | ⟨b,hb,e⟩
    · exact (fairTag_ne_mark a e).elim
    · exact originalValueTag_injective e ▸ hb
  · intro h _ ha
    rcases Set.mem_insert_iff.mp ha with e | ⟨b,hb,rfl⟩
    · exact Set.mem_insert_iff.mpr (Or.inl e)
    · exact Set.mem_insert_of_mem _ ⟨b,h hb,rfl⟩

theorem actualCopies_subset_iff {point : ℕ→Cantor→Cantor}
    (inj : Injective (fun p : ℕ × Cantor => point p.1 p.2)) (S T : Set Cantor) :
    actualCopies point S ⊆ actualCopies point T ↔ S⊆T := by
  constructor
  · intro h x hx
    obtain ⟨m,y,hy,he⟩ := h ⟨0,x,hx,rfl⟩
    have e : (m,y)=(0,x) := inj he
    exact (Prod.mk.inj e).2 ▸ hy
  · intro h y
    rintro ⟨m,x,hx,rfl⟩
    exact ⟨m,x,h hx,rfl⟩

private theorem actualCopies_union (point : ℕ→Cantor→Cantor) (S T : Set Cantor) :
    actualCopies point (S∪T) = actualCopies point S ∪ actualCopies point T := by
  ext z
  constructor
  · rintro ⟨m,x,(h | h),rfl⟩
    · exact Or.inl ⟨m,x,h,rfl⟩
    · exact Or.inr ⟨m,x,h,rfl⟩
  · rintro (⟨m,x,h,rfl⟩ | ⟨m,x,h,rfl⟩)
    · exact ⟨m,x,Or.inl h,rfl⟩
    · exact ⟨m,x,Or.inr h,rfl⟩

private theorem actualCopies_countable (point : ℕ→Cantor→Cantor) {S : Set Cantor}
    (hS : S.Countable) : (actualCopies point S).Countable := by
  have eq : actualCopies point S =
      (fun p : ℕ×Cantor=>point p.1 p.2) '' ((univ : Set ℕ) ×ˢ S) := by
    ext z
    constructor
    · rintro ⟨m,x,hx,rfl⟩
      exact ⟨(m,x),⟨mem_univ _,hx⟩,rfl⟩
    · rintro ⟨⟨m,x⟩,hx,rfl⟩
      exact ⟨m,x,hx.2,rfl⟩
  rw [eq]
  exact (Set.countable_univ.prod hS).image _

private def fairSymbolRead (q : ValueList) : ValueList
  | 0 => fairMark
  | i+1 => originalValueTag (q i)

private theorem fairSymbolRead_range (q : ValueList) : range (fairSymbolRead q) = fairSymbols q := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | zero => exact Set.mem_insert _ _
    | succ i => exact Set.mem_insert_of_mem _ ⟨q i,mem_range_self _,rfl⟩
  · intro hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨_,⟨i,rfl⟩,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨i+1,rfl⟩

/-- The same insertion is used for every range, independently of all
pairs. A common mark ensures that the intersection column is always
nonempty, including genuinely disjoint inputs. -/
def actualFairCopy {U : ℕ→Set ValueList} (B : ActualThreeColumnBank U)
    (q : ValueList) (i : ℕ) : Cantor :=
  B.point (Nat.unpair i).1 (fairSymbolRead q (Nat.unpair i).2)

theorem actualFairCopy_measurable {U : ℕ→Set ValueList} (B : ActualThreeColumnBank U) :
    Measurable (actualFairCopy B) := by
  have tag : Measurable originalValueTag := by
    refine measurable_pi_iff.mpr fun k => ?_
    cases k with
    | zero => exact measurable_const
    | succ k => exact measurable_pi_apply k
  refine measurable_pi_iff.mpr fun i =>
    (B.continuous_slice (Nat.unpair i).1).measurable.comp ?_
  change Measurable (fun q : ValueList => fairSymbolRead q (Nat.unpair i).2)
  cases e : (Nat.unpair i).2 with
  | zero =>
    simpa only [e,fairSymbolRead] using (measurable_const : Measurable (fun _ : ValueList => fairMark))
  | succ j =>
    exact tag.comp (measurable_pi_apply j)

theorem actualFairCopy_range {U : ℕ→Set ValueList} (B : ActualThreeColumnBank U) (q : ValueList) :
    range (actualFairCopy B q) = actualCopies B.point (fairSymbols q) := by
  rw [← fairSymbolRead_range]
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(Nat.unpair i).1,_,mem_range_self _,rfl⟩
  · rintro ⟨m,_,⟨j,rfl⟩,rfl⟩
    exact ⟨Nat.pair m j,by simp [actualFairCopy,Nat.unpair_pair]⟩

theorem actualFairCopy_ranges_subset_iff {U : ℕ→Set ValueList} (B : ActualThreeColumnBank U)
    (q r : ValueList) : range (actualFairCopy B q) ⊆ range (actualFairCopy B r) ↔ range q ⊆ range r := by
  rw [actualFairCopy_range,actualFairCopy_range]
  exact (actualCopies_subset_iff B.independent _ _).trans (fairSymbols_subset_iff q r)

theorem actualFairCopy_range_eq_iff {U : ℕ→Set ValueList} (B : ActualThreeColumnBank U)
    (q r : ValueList) : rawRangeSetoid.r (actualFairCopy B q) (actualFairCopy B r) ↔
      rawRangeSetoid.r q r := by
  change range (actualFairCopy B q) = range (actualFairCopy B r) ↔ range q = range r
  constructor
  · intro e
    exact subset_antisymm ((actualFairCopy_ranges_subset_iff B q r).mp e.le)
      ((actualFairCopy_ranges_subset_iff B r q).mp e.ge)
  · intro e
    exact subset_antisymm ((actualFairCopy_ranges_subset_iff B q r).mpr e.le)
      ((actualFairCopy_ranges_subset_iff B r q).mpr e.ge)

private def fairColumnSymbols (S T : Set Cantor) : ℕ → Set Cantor
  | 0 => S∩T
  | 1 => S\T
  | _+2 => T\S

private theorem fairColumnSymbols_cases (c : ℕ) (hc : c<3) : c=0∨c=1∨c=2 := by omega

private theorem fairColumnSymbols_apart (S T : Set Cantor) (i j : ℕ)
    (hi : i<3) (hj : j<3) (ne : i≠j) :
    Disjoint (fairColumnSymbols S T i) (fairColumnSymbols S T j) := by
  rw [Set.disjoint_left]
  rcases fairColumnSymbols_cases i hi with rfl | rfl | rfl <;>
    rcases fairColumnSymbols_cases j hj with rfl | rfl | rfl <;>
    simp_all [fairColumnSymbols]

/-- At each incomparable pair, realize the same three-column pattern
using exactly the two ranges produced by the fixed insertion. -/
theorem actualFairCopy_realizes_incomparable_array {U : ℕ→Set ValueList}
    (B : ActualThreeColumnBank U) (q r : ValueList)
    (left : ¬ range q ⊆ range r) (right : ¬ range r ⊆ range q) :
    ∃ z : ValueList,Injective z ∧ (∀ j,z∈U j) ∧
      rawRangeSetoid.r (actualColumnPairRead 1 z) (actualFairCopy B q) ∧
      rawRangeSetoid.r (actualColumnPairRead 2 z) (actualFairCopy B r) := by
  let S := fairSymbols q
  let T := fairSymbols r
  let A (c : ℕ) := actualCopies B.point (fairColumnSymbols S T c)
  have nS : ¬ S ⊆ T := fun h => left ((fairSymbols_subset_iff q r).mp h)
  have nT : ¬ T ⊆ S := fun h => right ((fairSymbols_subset_iff r q).mp h)
  have sc : S.Countable := ((countable_range q).image originalValueTag).insert fairMark
  have tc : T.Countable := ((countable_range r).image originalValueTag).insert fairMark
  have n (c : ℕ) (hc : c<3) : (fairColumnSymbols S T c).Nonempty := by
    rcases fairColumnSymbols_cases c hc with rfl | rfl | rfl
    · exact ⟨fairMark,Set.mem_insert _ _,Set.mem_insert _ _⟩
    · exact Set.not_subset.mp nS
    · exact Set.not_subset.mp nT
  have ac (c : ℕ) (hc : c<3) : (A c).Countable := by
    apply actualCopies_countable
    rcases fairColumnSymbols_cases c hc with rfl | rfl | rfl
    · exact sc.mono inter_subset_left
    · exact sc.mono sdiff_subset
    · exact tc.mono sdiff_subset
  have af : ActualFreshColumnSupplies A :=
    fun c hc V mV v F f => B.abundant _ (n c hc) V mV v F f
  have dis (i j : ℕ) (hi : i<3) (hj : j<3) (ne : i≠j) : Disjoint (A i) (A j) := by
    rw [Set.disjoint_left]
    rintro _ ⟨m,a,ha,rfl⟩ ⟨k,b,hb,e⟩
    have ep : (k,b)=(m,a) := B.independent e
    have he : b=a := (Prod.mk.inj ep).2
    exact (Set.disjoint_left.mp (fairColumnSymbols_apart S T i j hi hj ne)) ha (he ▸ hb)
  have good : ActualArrayHasGoodSections U A := by
    intro j p valid
    apply B.good j p
    intro i
    obtain ⟨m,x,_,hx⟩ := valid i
    exact ⟨m,x,hx⟩
  obtain ⟨z,inj,rangeZ,tests⟩ := actual_fair_threeColumn_array A ac af dis U good
  have leftSet : (S∩T)∪(S\T)=S := by rw [inter_union_sdiff]
  have rightSet : (S∩T)∪(T\S)=T := by rw [inter_comm,inter_union_sdiff]
  refine ⟨z,inj,tests,?_ ,?_⟩
  · change range (actualColumnPairRead 1 z) = range (actualFairCopy B q)
    rw [actualColumnPairRead_range,rangeZ 0 (by decide),rangeZ 1 (by decide),actualFairCopy_range]
    change actualCopies B.point (S∩T) ∪ actualCopies B.point (S\T) = actualCopies B.point S
    rw [← actualCopies_union,leftSet]
  · change range (actualColumnPairRead 2 z) = range (actualFairCopy B r)
    rw [actualColumnPairRead_range,rangeZ 0 (by decide),rangeZ 2 (by decide),actualFairCopy_range]
    change actualCopies B.point (S∩T) ∪ actualCopies B.point (T\S) = actualCopies B.point T
    rw [← actualCopies_union,rightSet]

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actualFairCopy_realizes_incomparable_array
