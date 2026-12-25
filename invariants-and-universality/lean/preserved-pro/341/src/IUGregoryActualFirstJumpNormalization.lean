import IUGregoryMeasurableIncreasingNaturalEnumeration
import IUGregoryFragmentRecords
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Lean.Elab.Tactic.Omega

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open scoped Classical

/-- The two tags are literally disjoint at bit zero. All pads are
fixed, independent of the input, and distinguished by a live bit. -/
def originalValueTag (x : Cantor) : Cantor
  | 0 => true
  | k + 1 => x k

def originalPad (n : ℕ) : Cantor
  | 0 => false
  | k + 1 => decide (k = n)

theorem originalValueTag_injective : Injective originalValueTag := by
  intro x y e
  funext k
  exact congrFun e (k + 1)

theorem originalPad_injective : Injective originalPad := by
  intro i j e
  have h : decide (i = i) = decide (i = j) := congrFun e (i + 1)
  simpa using h.symm

theorem originalValueTag_not_pad (x : Cantor) (n : ℕ) :
    originalValueTag x ≠ originalPad n := by
  intro e
  have h : true = false := congrFun e 0
  cases h

def originalCandidates (q : ValueList) (n : ℕ) : Cantor :=
  if n % 2 = 0 then originalPad (n / 2) else originalValueTag (q (n / 2))

theorem originalCandidates_even (q : ValueList) (n : ℕ) :
    originalCandidates q (2*n) = originalPad n := by
  have m : (2*n) % 2 = 0 := by omega
  have d : (2*n) / 2 = n := by omega
  simp [originalCandidates, m, d]

theorem originalCandidates_odd (q : ValueList) (n : ℕ) :
    originalCandidates q (2*n+1) = originalValueTag (q n) := by
  have m : (2*n+1) % 2 ≠ 0 := by omega
  have d : (2*n+1) / 2 = n := by omega
  simp [originalCandidates, m, d]

theorem originalCandidates_range (q : ValueList) :
    range (originalCandidates q) = range originalPad ∪ originalValueTag '' range q := by
  ext x
  constructor
  · rintro ⟨n,rfl⟩
    by_cases h : n % 2 = 0
    · exact Or.inl ⟨_, (ite_eq_left h).symm⟩
    · exact Or.inr ⟨q (n/2),mem_range_self _,(ite_eq_right h).symm⟩
  · rintro (⟨n,rfl⟩ | ⟨_,⟨n,rfl⟩,rfl⟩)
    · exact ⟨2*n,originalCandidates_even q n⟩
    · exact ⟨2*n+1,originalCandidates_odd q n⟩

theorem originalCandidates_measurable (n : ℕ) :
    Measurable (fun q => originalCandidates q n) := by
  by_cases h : n % 2 = 0
  · simp only [originalCandidates,h,ite_true]
    exact measurable_const
  · simp only [originalCandidates,h,ite_false]
    refine measurable_pi_iff.mpr fun k => ?_
    cases k with
    | zero => exact measurable_const
    | succ k => exact (measurable_pi_apply k).comp (measurable_pi_apply (n/2))

def originalFirstAt (q : ValueList) (n : ℕ) : Prop :=
  ∀ k < n, originalCandidates q k ≠ originalCandidates q n

theorem originalFirstAt_borel (n : ℕ) : MeasurableSet {q | originalFirstAt q n} := by
  have e : {q | originalFirstAt q n} =
      ⋂ k : ℕ, {q | k < n → originalCandidates q k ≠ originalCandidates q n} := by
    ext q
    simp only [originalFirstAt,mem_ofPred_eq,mem_iInter]
  rw [e]
  refine MeasurableSet.iInter fun k => ?_
  by_cases h : k < n
  · simp only [h,true_implies]
    exact (measurableSet_eq_fun (originalCandidates_measurable k) (originalCandidates_measurable n)).compl
  · simp [h]

theorem originalFirstAt_even (q : ValueList) (n : ℕ) : originalFirstAt q (2*n) := by
  intro k hk
  rw [originalCandidates_even]
  by_cases e : k % 2 = 0
  · rw [originalCandidates,ite_eq_left e]
    intro h
    have hd := originalPad_injective h
    omega
  · rw [originalCandidates,ite_eq_right e]
    exact originalValueTag_not_pad _ _

theorem originalFirstAt_infinite (q : ValueList) :
    (Set.ofPred (originalFirstAt q)).Infinite := by
  have hinj : Injective (fun n : ℕ => 2*n) := by
    intro i j h
    change 2 * i = 2 * j at h
    omega
  have H : (range (fun n : ℕ => 2*n)).Infinite := (infinite_range_iff hinj).mpr inferInstance
  exact H.mono (by rintro _ ⟨n,rfl⟩; exact originalFirstAt_even q n)

theorem originalFirstAt_covers (q : ValueList) (n : ℕ) :
    ∃ k, originalFirstAt q k ∧ originalCandidates q k = originalCandidates q n := by
  let P (i : ℕ) := originalCandidates q i = originalCandidates q n
  have existsP : ∃ k, P k := ⟨n,rfl⟩
  refine ⟨Nat.find existsP,?_,Nat.find_spec existsP⟩
  intro j hj eq
  exact (Nat.find_min existsP hj) (eq.trans (Nat.find_spec existsP))

/-- One new row per value in the fixed padded roster. Unlike an index
tag on each row, this preserves range equality in the presence of
repetitions, in both directions. -/
noncomputable def normalizedOriginal (q : ValueList) : ValueList :=
  fun k => originalCandidates q (Nat.nth (originalFirstAt q) k)

theorem normalizedOriginal_injective_rows (q : ValueList) : Injective (normalizedOriginal q) := by
  intro i j e
  have pos := originalFirstAt_infinite q
  rcases lt_trichotomy i j with h | h | h
  · have hi := (Nat.nth_lt_nth pos).mpr h
    exact ((Nat.nth_mem_of_infinite pos j) _ hi e).elim
  · exact h
  · have hj := (Nat.nth_lt_nth pos).mpr h
    exact ((Nat.nth_mem_of_infinite pos i) _ hj e.symm).elim

theorem normalizedOriginal_measurable : Measurable normalizedOriginal := by
  refine measurable_pi_iff.mpr fun n => ?_
  have mn := measurable_nth_infinite_family originalFirstAt originalFirstAt_borel
    originalFirstAt_infinite n
  have M : Measurable (fun p : ValueList × ℕ => originalCandidates p.1 p.2) :=
    measurable_from_prod_countable_left originalCandidates_measurable
  exact M.comp (measurable_id.prodMk mn)

theorem normalizedOriginal_range (q : ValueList) :
    range (normalizedOriginal q) = range originalPad ∪ originalValueTag '' range q := by
  rw [← originalCandidates_range]
  refine subset_antisymm ?_ ?_
  · rintro x ⟨i,rfl⟩
    exact ⟨Nat.nth (originalFirstAt q) i,rfl⟩
  · rintro x ⟨i,rfl⟩
    obtain ⟨j,hj,e⟩ := originalFirstAt_covers q i
    have h : j ∈ range (Nat.nth (originalFirstAt q)) :=
      Nat.subset_range_nth hj
    obtain ⟨k,rfl⟩ := h
    exact ⟨k,e⟩

theorem normalizedOriginal_ranges_subset_iff (q r : ValueList) :
    range (normalizedOriginal q) ⊆ range (normalizedOriginal r) ↔ range q ⊆ range r := by
  rw [normalizedOriginal_range,normalizedOriginal_range]
  constructor
  · intro e x hx
    rcases e (Or.inr ⟨x,hx,rfl⟩) with ⟨n,h⟩ | ⟨y,hy,h⟩
    · exact (originalValueTag_not_pad x n h.symm).elim
    · exact originalValueTag_injective h ▸ hy
  · intro e _ h
    rcases h with h | ⟨y,hy,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨y,e hy,rfl⟩

theorem normalizedOriginal_ranges_eq_iff (q r : ValueList) :
    range (normalizedOriginal q) = range (normalizedOriginal r) ↔ range q = range r := by
  constructor
  · intro h
    exact subset_antisymm ((normalizedOriginal_ranges_subset_iff q r).mp h.le)
      ((normalizedOriginal_ranges_subset_iff r q).mp h.ge)
  · intro h
    exact subset_antisymm ((normalizedOriginal_ranges_subset_iff q r).mpr h.le)
      ((normalizedOriginal_ranges_subset_iff r q).mpr h.ge)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.normalizedOriginal_injective_rows
#print axioms InvariantsUniversality.GregoryFragment.normalizedOriginal_measurable
#print axioms InvariantsUniversality.GregoryFragment.normalizedOriginal_ranges_eq_iff
