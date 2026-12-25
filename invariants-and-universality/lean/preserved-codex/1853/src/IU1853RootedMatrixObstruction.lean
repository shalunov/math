import IU1853CompactLevelTransfer
import IU1853RootedLevelFailure

open Set Function MeasureTheory

namespace InvariantsUniversality.Return.CountableSeparation

open Milliken

/-- Book lines 725–728 via Todorcevic, Theorems 6.13 and 3.2.
A failure of separation would violate the somewhere-dense matrix
assertion on a rooted thinning. Representatives in different cones
are allowed unrelated lengths. Roots may lie at different levels. -/
theorem printed_1853_rooted_matrix_obstruction {N : Type*} [Countable N]
    (I : PrintedIdeal N) (hF : IsFrechet I) (ha : AnalyticSet (analyticIdealCodes I))
    (hb : AnalyticSet (analyticIdealCodes (polar I))) (hn : ¬ IsCountablySeparated I) :
    ∃ (n : ℕ) (f : (Front n → BinNode) → Bool) (a : ℕ → ℕ), a 0 = 0 ∧ StrictMono a ∧
      ∀ (j : ℕ) (r : Front n → BinNode), (∀ i,(r i).length ≤ a j) →
        ∀ b : Bool, ¬ DominatingMatrix f r (a (j+1)) b := by
  obtain ⟨n,c,l,hl,hbad⟩ := printed_1853_analytic_matrix_obstruction I hF ha hb hn
  obtain ⟨g,hg⟩ := compact_transfer c
  have hno (j : ℕ) (r : Front n → BinNode) (hr : ∀ i,(r i).length = l j) (b : Bool) :
      ¬ DominatingMatrix g r (l (j+1)) b :=
    fun h => hbad j r hr b (hg r _ b h)
  obtain ⟨f,a,ha0,hs,hf⟩ := root_failure g l hl hno
  refine ⟨n,f,a,ha0,hs,?_⟩
  intro j r hr b h
  apply hf j (fun i => padLevel (a j) (r i)) (fun i => padLevel_length (hr i)) b
  obtain ⟨X,hX,hb'⟩ := h
  exact ⟨X,fun i y hy hp => hX i y hy ((padLevel_prefix _ _).trans hp),hb'⟩

#print axioms printed_1853_rooted_matrix_obstruction

end InvariantsUniversality.Return.CountableSeparation
