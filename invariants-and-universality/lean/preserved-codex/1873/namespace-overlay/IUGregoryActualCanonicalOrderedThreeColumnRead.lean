import IUGregoryActualCanonicalThreeColumnCategory
import IUGregoryActualInjectiveFirstJumpOrderedTransfer
import Lean.Elab.Tactic.Omega

namespace InvariantsUniversality.GregoryFragment
open Set Function Filter Topology MeasureTheory
open InvariantsUniversality.GregoryPairs InvariantsUniversality.Chapter4.Interval1873Gregory
open scoped Classical Topology

def actualColumn (c : ℕ) (z : ValueList) : ValueList := fun i => z (3*i+c)

def actualColumnPairRead (c : ℕ) (z : ValueList) : ValueList :=
  fun i => if i%2=0 then actualColumn 0 z (i/2) else actualColumn c z (i/2)

theorem actualColumnPairRead_measurable (c : ℕ) :
    Measurable (actualColumnPairRead c) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases h : i%2=0
  · simp only [actualColumnPairRead,h,ite_true,actualColumn]
    exact measurable_pi_apply _
  · simp only [actualColumnPairRead,h,ite_false,actualColumn]
    exact measurable_pi_apply _

theorem actualColumnPairRead_range (c : ℕ) (z : ValueList) :
    range (actualColumnPairRead c z) = range (actualColumn 0 z) ∪ range (actualColumn c z) := by
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    by_cases h : i%2=0
    · exact Or.inl ⟨i/2,(ite_eq_left h).symm⟩
    · exact Or.inr ⟨i/2,(ite_eq_right h).symm⟩
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · refine ⟨2*i,?_⟩
      have h : (2*i)%2=0 := by omega
      have e : (2*i)/2=i := by omega
      simp [actualColumnPairRead,h,e]
    · refine ⟨2*i+1,?_⟩
      have e : (2*i+1)/2=i := by omega
      simp [actualColumnPairRead,e]

theorem actualColumnPairRead_apart (z : ValueList) (iz : Injective z) :
    ¬ rawRangeSetoid.r (actualColumnPairRead 1 z) (actualColumnPairRead 2 z) := by
  change range (actualColumnPairRead 1 z) ≠ range (actualColumnPairRead 2 z)
  rw [actualColumnPairRead_range,actualColumnPairRead_range]
  intro e
  have member : z 1 ∈ range (actualColumn 0 z) ∪ range (actualColumn 1 z) :=
    Or.inr ⟨0,rfl⟩
  rcases e ▸ member with ⟨i,hi⟩ | ⟨i,hi⟩
  · have h : 3*i=1 := iz hi
    omega
  · have h : 3*i+2=1 := iz hi
    omega

def actualApartColumnPair (z : InjectiveFirstJumpList) : PairApart rawRangeSetoid :=
  ⟨(actualColumnPairRead 1 z.val,actualColumnPairRead 2 z.val),
    actualColumnPairRead_apart z.val z.property⟩

theorem actualApartColumnPair_measurable : Measurable actualApartColumnPair :=
  (((actualColumnPairRead_measurable 1).comp measurable_subtype_coe).prodMk
    ((actualColumnPairRead_measurable 2).comp measurable_subtype_coe)).subtype_mk

private theorem blockSwap_triple (k i c : ℕ) (hc : c < 3) :
    blockSwap (3*k) (3*i+c) = 3*(blockSwap k i)+c := by
  change blockSwapFun (3*k) (3*i+c) = 3*blockSwapFun k i+c
  by_cases e₁ : i < k
  · have h₁ : 3*i+c < 3*k := by omega
    simp only [blockSwapFun,ite_eq_left h₁,ite_eq_left e₁]
    omega
  · have h₁ : ¬ 3*i+c < 3*k := by omega
    by_cases e₂ : i < k+k
    · have h₂ : 3*i+c < 3*k+3*k := by omega
      simp only [blockSwapFun,ite_eq_right h₁,ite_eq_left h₂,ite_eq_right e₁,ite_eq_left e₂]
      omega
    · have h₂ : ¬ 3*i+c < 3*k+3*k := by omega
      simp only [blockSwapFun,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right e₁,ite_eq_right e₂]

theorem actualColumn_range_of_swap (z : ValueList) (c k : ℕ) (hc : c<3) :
    range (actualColumn c (actualArrayBlockSwap (3*k) z)) = range (actualColumn c z) := by
  have eq : actualColumn c (actualArrayBlockSwap (3*k) z) =
      (actualColumn c z) ∘ blockSwap k := by
    funext i
    unfold actualColumn
    rw [actualArrayBlockSwap_reads,blockSwap_triple k i c hc]
    rfl
  rw [eq]
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨blockSwap k i,rfl⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨j,rfl⟩ := (blockSwap k).surjective i
    exact ⟨j,rfl⟩

theorem actualColumnPairRead_range_of_swap (z : ValueList) (c k : ℕ) (hc : c<3) :
    rawRangeSetoid.r (actualColumnPairRead c (actualArrayBlockSwap (3*k) z))
      (actualColumnPairRead c z) := by
  change range (actualColumnPairRead c (actualArrayBlockSwap (3*k) z)) =
    range (actualColumnPairRead c z)
  rw [actualColumnPairRead_range,actualColumnPairRead_range,
    actualColumn_range_of_swap z 0 k (by decide),actualColumn_range_of_swap z c k hc]

theorem actualArrayBlockSwap_injective_iff (z : ValueList) (m : ℕ) :
    Injective (actualArrayBlockSwap m z) ↔ Injective z := by
  constructor
  · intro h x y e
    obtain ⟨a,rfl⟩ := (blockSwap m).surjective x
    obtain ⟨b,rfl⟩ := (blockSwap m).surjective y
    exact congrArg (blockSwap m) (h e)
  · intro h
    exact h.comp (blockSwap m).injective

/-- Scalar membership bits on ordered incomparable pairs have the
same fixed comeager value in the actual three-column arrays. -/
theorem actual_residual_bool_of_ordered_incomparable_read
    (color : PairApart rawRangeSetoid → Bool) (mc : Measurable color)
    (inv : ∀ p q : PairApart rawRangeSetoid,
      rawRangeSetoid.r p.val.1 q.val.1 → rawRangeSetoid.r p.val.2 q.val.2 →
      color p = color q) :
    ∃ k : Bool, {z : ValueList | ∀ h : Injective z,color (actualApartColumnPair ⟨z,h⟩) = k}
      ∈ residual ValueList := by
  let full (z : ValueList) := if h : Injective z then color (actualApartColumnPair ⟨z,h⟩) else false
  have mTrue : MeasurableSet {z | full z = true} := by
    let U : Set InjectiveFirstJumpList := {p | color (actualApartColumnPair p) = true}
    have mU : MeasurableSet U :=
      (mc.comp actualApartColumnPair_measurable) (measurableSet_singleton true)
    have e : (Subtype.val : InjectiveFirstJumpList → ValueList) '' U = {z | full z = true} := by
      ext z
      constructor
      · rintro ⟨⟨q,h⟩,hq,rfl⟩
        simpa only [U,mem_ofPred_eq,full,dite_eq_left h] using hq
      · intro hz
        by_cases h : Injective z
        · exact ⟨⟨z,h⟩,by simpa only [U,mem_ofPred_eq,full,dite_eq_left h] using hz,rfl⟩
        · have no : false = true := by simpa only [mem_ofPred_eq,full,dite_eq_right h] using hz
          cases no
    rw [← e]
    exact (MeasurableEmbedding.subtype_coe firstJump_injectiveLists_borel).measurableSet_image.mpr mU
  have m : Measurable full := by
    refine measurable_to_countable' fun b => ?_
    cases b with
    | true => exact mTrue
    | false =>
      have eq : {z | full z = false} = {z | full z = true}ᶜ := by
        ext z
        cases e : full z <;> simp [e]
      change MeasurableSet {z | full z = false}
      rw [eq]
      exact mTrue.compl
  have invariant (n : ℕ) (z : ValueList) : full (actualArrayBlockSwap (3*n) z) = full z := by
    by_cases h : Injective z
    · have hn := (actualArrayBlockSwap_injective_iff z (3*n)).mpr h
      simp only [full,dite_eq_left hn,dite_eq_left h]
      exact inv _ _ (actualColumnPairRead_range_of_swap z 1 n (by decide))
        (actualColumnPairRead_range_of_swap z 2 n (by decide))
    · have hn := fun hh => h ((actualArrayBlockSwap_injective_iff z (3*n)).mp hh)
      simp only [full,dite_eq_right hn,dite_eq_right h]
  obtain ⟨k,hk⟩ := actual_residual_bool_on_three_column_invariant full m invariant
  refine ⟨k,Filter.mem_of_superset hk ?_⟩
  intro z hz h
  simpa only [mem_ofPred_eq,full,dite_eq_left h] using hz

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actualColumnPairRead_apart
#print axioms InvariantsUniversality.GregoryFragment.actual_residual_bool_of_ordered_incomparable_read
