import IU1853RootedMatrixObstruction

open Set Function MeasureTheory

namespace InvariantsUniversality.Return.CountableSeparation

open Milliken

/-- The one-factor case of the dense matrix argument, Chapter 3, §3.2.
Either every first-level cone has a false representative, or some such
cone is entirely true. Both alternatives give actual product witnesses. -/
theorem one_factor_matrix (f : (Front 0 → BinNode) → Bool) (a : ℕ → ℕ) :
    ∃ (j : ℕ) (r : Front 0 → BinNode), (∀ i,(r i).length ≤ a j) ∧
      ∃ b : Bool, DominatingMatrix f r (a (j+1)) b := by
  let c (x : BinNode) := f (fun _ => x)
  have one (z : Front 0 → BinNode) : f z = c (z (frontBase 0)) := by
    apply congrArg f
    funext i
    have he : i = frontBase 0 := Subtype.ext (List.eq_nil_of_length_eq_zero i.property)
    exact congrArg z he
  by_cases h : ∀ y : BinNode, y.length = a 1 → ∃ x, y <+: x ∧ c x = false
  · refine ⟨0,fun _ => [],fun _ => Nat.zero_le _,false,fun _ => {x | c x = false},?_,?_⟩
    · intro i y hy _
      obtain ⟨x,hx,hc⟩ := h y hy
      exact ⟨x,hc,hx⟩
    · intro z hz
      exact (one z).trans (hz (frontBase 0))
  · push Not at h
    obtain ⟨y,hy,hc⟩ := h
    refine ⟨1,fun _ => y,fun _ => hy.le,true,fun _ => {x | y <+: x},?_,?_⟩
    · exact fun _ z _ hz => ⟨z,hz,List.prefix_rfl⟩
    · exact fun z hz => (one z).trans (Bool.eq_true_of_not_eq_false (hc _ (hz (frontBase 0))))

/-- Every prospective failure for the original pair must survive
the full product test with a strictly positive frontier depth.
All greater depths and all skipped level sequences remain in scope. -/
theorem printed_1853_positive_frontier_obstruction {N : Type*} [Countable N]
    (I : PrintedIdeal N) (hF : IsFrechet I) (ha : AnalyticSet (analyticIdealCodes I))
    (hb : AnalyticSet (analyticIdealCodes (polar I))) (hn : ¬ IsCountablySeparated I) :
    ∃ n : ℕ, 0 < n ∧ ∃ (f : (Front n → BinNode) → Bool) (a : ℕ → ℕ),
      a 0 = 0 ∧ StrictMono a ∧
      ∀ (j : ℕ) (r : Front n → BinNode), (∀ i,(r i).length ≤ a j) →
        ∀ b : Bool, ¬ DominatingMatrix f r (a (j+1)) b := by
  obtain ⟨n,f,a,ha0,hs,hbad⟩ := printed_1853_rooted_matrix_obstruction I hF ha hb hn
  cases n with
  | zero =>
    obtain ⟨j,r,hr,b,hb'⟩ := one_factor_matrix f a
    exact (hbad j r hr b hb').elim
  | succ n => exact ⟨n+1,Nat.succ_pos n,f,a,ha0,hs,hbad⟩

#print axioms one_factor_matrix
#print axioms printed_1853_positive_frontier_obstruction

end InvariantsUniversality.Return.CountableSeparation
