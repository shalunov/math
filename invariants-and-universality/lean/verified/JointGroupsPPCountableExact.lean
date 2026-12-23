module
public import JointGroupsPPShapeExact

@[expose] public section
open scoped Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def finiteReadyLengths (cut : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (Finset.range (k+1)).filter (fun n => cut n ≤ k)

theorem finiteReadyLengths_spec {cut : ℕ → ℕ} {k n : ℕ}
    (h : n ∈ finiteReadyLengths cut k) : cut n ≤ k := (Finset.mem_filter.mp h).2

def chosenReadyLength (cut : ℕ → ℕ) (k : ℕ) : Option {n // cut n ≤ k} :=
  if h : (finiteReadyLengths cut k).Nonempty then
    some ⟨(finiteReadyLengths cut k).max' h,
      finiteReadyLengths_spec (Finset.max'_mem _ _)⟩
  else none

theorem chosenReadyLength_eventual (cut : ℕ → ℕ) (i : ℕ) :
    ∃ N : ℕ, ∀ k ≥ N, ∃ p : {n // cut n ≤ k},
      chosenReadyLength cut k = some p ∧ i < p.val := by
  refine ⟨max (i+1) (cut (i+1)),fun k hk => ?_⟩
  have hM : i+1 ∈ finiteReadyLengths cut k :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left _ _).trans hk)),
      (le_max_right _ _).trans hk⟩
  let hp : (finiteReadyLengths cut k).Nonempty := ⟨_,hM⟩
  refine ⟨⟨(finiteReadyLengths cut k).max' hp,
    finiteReadyLengths_spec (Finset.max'_mem _ _)⟩,by simp [chosenReadyLength,hp],?_⟩
  exact lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_max' _ _ hM)

theorem countable_pp_compactness_of_sequenceQuotient {A : Type u} [AddCommGroup A]
    (F : ℕ → PPInstance (SequenceQuotient A))
    (h : ∀ n, ∃ x, ∀ i < n, x ∈ (F i).solutions) :
    ∃ x, ∀ i, x ∈ (F i).solutions := by
  choose x hx using h
  choose y hy using hx
  choose X hX using fun n => sequenceMk_surjective (x n)
  choose Y hY using fun n i hi j => sequenceMk_surjective (y n i hi j)
  choose C hC using fun i j => sequenceMk_surjective ((F i).2 j)
  have he (n : ℕ) (i : Fin n) : ∃ N : ℕ, ∀ k ≥ N,
      (F i.val).1.Solves A (fun j => C i.val j k) (X n k)
        (fun j => Y n i.val i.isLt j k) := by
    apply PPShape.sequence_eventual
    have hp : sequenceMk ∘ C i.val = (F i.val).2 := funext (hC i.val)
    have hq : sequenceMk ∘ Y n i.val i.isLt = y n i.val i.isLt :=
      funext (hY n i.val i.isLt)
    rw [hp,hq,hX n]
    exact hy n i.val i.isLt
  choose cut hcut using fun n => finite_eventual_bound _ (he n)
  let x₀ (k : ℕ) : A :=
    match chosenReadyLength cut k with
    | none => 0
    | some p => X p.val k
  let y₀ (i : ℕ) (j : Fin (F i).1.aux) (k : ℕ) : A :=
    match chosenReadyLength cut k with
    | none => 0
    | some p => if hi : i < p.val then Y p.val i hi j k else 0
  refine ⟨sequenceMk x₀,fun i => ⟨sequenceMk ∘ y₀ i,?_⟩⟩
  have hc : sequenceMk ∘ C i = (F i).2 := funext (hC i)
  rw [← hc]
  apply PPShape.sequence_of_eventual
  obtain ⟨N,hN⟩ := chosenReadyLength_eventual cut i
  refine ⟨N,fun k hk => ?_⟩
  obtain ⟨p,hp,hi⟩ := hN k hk
  have hxx : x₀ k = X p.val k := by simp [x₀,hp]
  have hyy : (fun j => y₀ i j k) = (fun j => Y p.val i hi j k) := by
    funext j
    simp [y₀,hp,hi]
  rw [hxx,hyy]
  exact hcut p.val k p.property ⟨i,hi⟩

#print axioms countable_pp_compactness_of_sequenceQuotient
end
end IU.Root.Ch17.JointGroups
