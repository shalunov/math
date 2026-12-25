import IU1853OriginalMatrix
import IU1853CountablePairGenerated

open Set Function MeasureTheory
open scoped Cardinal

namespace InvariantsUniversality.Return.CountableSeparation

open Milliken Milliken.HL

/-- The actual finite dichotomy of Lemma 3.16 on a rooted sampled tree.
The color is given on the product, with no prescribed extension to
other tuples. The positive color is true and the negative color false. -/
theorem sampled_product_dichotomy (ι : Type) [Finite ι] [Nonempty ι]
    {s : ℕ → ℕ} (hs : StrictMono s) (h0 : s 0 = 0) :
    ∃ l ≥ 2, ∀ M : ι → Set BinNode, OnTree s M → Covers s l M →
    ∀ c : {z // InProduct M z} → Bool,
      (∃ N, ∃ hn : SubBox N M, OnTree s N ∧ Covers s 1 N ∧
        ∀ z, ∀ hz : InProduct N z, c ⟨z,fun i => hn i (hz i)⟩ = false) ∨
      ∃ j < l, ∃ r, r ∈ vectorLevel s j ∧ RootBelow s (j+1) r ∧
        ∃ N, ∃ hn : SubBox N M, OnTree s N ∧ CoversAbove s (j+1) r N ∧
          ∀ z, ∀ hz : InProduct N z, c ⟨z,fun i => hn i (hz i)⟩ = true := by
  obtain ⟨l,hl,hf⟩ := sampled_finite_split ι hs h0
  exact ⟨l,hl,fun _ ht hc c => hf.on_product ht hc c⟩

/-- Lemma 3.16, including the projected leaves and all selected-depth
equations, with no lower-dimensional partition hypothesis left. -/
theorem sampled_section_finder {ι : Type} [Finite ι] [Nonempty ι]
    {a b : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}
    (ha : StrictMono a) (h0 : a 0 = 0) (hb : StrictMono b)
    (hp : Normalized a b P) (hno : NoAvoidProduct a b P)
    (k : ℕ) {t : BinNode} (ht : InTree b t) :
    Nonempty (ProjectedSection a b P k t) :=
  section_goal_projected (oneHD_all ι) ha h0 hb hp hno k ht

/-- Classification of orthogonal pairs, book §18.5.3, end:orthogonal.
All three clauses use the very same ideal. -/
theorem printed_1853_classification_of_orthogonal_pairs
    {N : Type*} [Countable N] [Infinite N] (I : PrintedIdeal N) (hF : IsFrechet I) :
    ((AnalyticSet (analyticIdealCodes I) ∧ AnalyticSet (analyticIdealCodes (polar I))) ↔
      (omegaWitnessNumber I ≤ ℵ₀ ∧ omegaWitnessNumber (polar I) ≤ ℵ₀)) ∧
    ((omegaWitnessNumber I ≤ ℵ₀ ∧ omegaWitnessNumber (polar I) ≤ ℵ₀) ↔ GeneratedClass I) ∧
    (GeneratedClass I ↔
      (AnalyticSet (analyticIdealCodes I) ∧ AnalyticSet (analyticIdealCodes (polar I)))) := by
  have h12 := fun h => printed_1853_analytic_pair_countable I hF (And.left h) (And.right h)
  have h23 := printed_1853_countable_pair_generated I hF
  have h31 := generated_implies_both_analytic (I := I)
  exact ⟨⟨h12,fun h => h31 (h23 h)⟩,
    ⟨h23,fun h => h12 (h31 h)⟩,⟨h31,fun h => h23 (h12 h)⟩⟩

#print axioms sampled_product_dichotomy
#print axioms sampled_section_finder
#print axioms printed_1853_classification_of_orthogonal_pairs

end InvariantsUniversality.Return.CountableSeparation
