import IU1853SampledCompactness
import IU1853BadMonotonicity

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

/-- A single colouring on the lower-dimensional product witnessing
failure of both alternatives at the indicated scheduled levels. -/
def LowerFailure (ι : Type) (s : ℕ → ℕ) : Prop :=
  ∃ f : (ι → BinNode) → Bool,
    (¬ DominatingMatrix f (fun _ => []) (s 1) false) ∧
    ∀ j (r : ι → BinNode), (∀ i, (r i).length = s j) →
      ¬ DominatingMatrix f r (s (j+1)) true

/-- The splitting depth is uniform over covering matrices and their
colourings. The second alternative allows any earlier vector cone. -/
def FiniteSplit (ι : Type) (s : ℕ → ℕ) (l : ℕ) : Prop :=
  ∀ (M : ι → Set BinNode), Covers s l M → ∀ c : (ι → BinNode) → Bool,
    (∃ N : ι → Set BinNode, (∀ i, N i ⊆ M i) ∧ Covers s 1 N ∧
      ∀ z, InProduct N z → c z = false) ∨
    (∃ j < l, ∃ r : ι → BinNode, (∀ i, (r i).length = s j) ∧
      ∃ N : ι → Set BinNode, (∀ i, N i ⊆ M i) ∧ CoversAbove s (j+1) r N ∧
        ∀ z, InProduct N z → c z = true)

/-- If no depth works, sample one counterexample at each depth.
Either type of monochromatic matrix of the limit would already
provide a split on one of those counterexamples. -/
theorem finite_split_or_failure (ι : Type) [Finite ι] {s : ℕ → ℕ} (hs : StrictMono s) :
    (∃ l ≥ 2, FiniteSplit ι s l) ∨ LowerFailure ι s := by
  classical
  by_cases h : ∃ l ≥ 2, FiniteSplit ι s l
  · exact Or.inl h
  right
  have hbad (t : ℕ) : ¬ FiniteSplit ι s (max t 2) :=
    fun ht => h ⟨max t 2,le_max_right _ _,ht⟩
  simp only [FiniteSplit,not_forall,Classical.not_imp] at hbad
  choose M hM c hno using hbad
  obtain ⟨f,hf⟩ :=
    sampled_compactness hs M (fun t => (hM t).mono hs (le_max_left _ _)) c
  refine ⟨f,?_,?_⟩
  · intro hfalse
    obtain ⟨t,_,N,hsub,hcov,hc⟩ := hf (fun _ => []) 1 false hfalse
    exact hno t (Or.inl ⟨N,hsub,fun i u hu => hcov i u hu List.nil_prefix,hc⟩)
  · intro j r hr htrue
    obtain ⟨t,ht,N,hsub,hcov,hc⟩ := hf r (j+1) true htrue
    have hj : j < max t 2 :=
      ((le_max_left (j+1) 2).trans ht).trans (le_max_left _ _)
    exact hno t (Or.inr ⟨j,hj,r,hr,N,hsub,hcov,hc⟩)

#print axioms finite_split_or_failure

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
