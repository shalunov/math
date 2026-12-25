import IU1853BinarySplit
import IU1853BinaryRecursion
import IU1853BinaryTypes

open Set Function MeasureTheory

namespace InvariantsUniversality.Return.CountableSeparation

/-- The union of nested compatible words, read one coordinate at
a time. This applies even when the chain skips levels. -/
theorem nested_baire_limit (w : ℕ → BaireWord)
    (hlen : ∀ n, (w n).1 < (w (n+1)).1)
    (hnest : ∀ n, (w (n+1)).cylinder ⊆ (w n).cylinder) :
    ∃ z, ∀ n, z ∈ (w n).cylinder := by
  have hle (n : ℕ) : n ≤ (w n).1 := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact (Nat.succ_le_succ ih).trans (hlen n)
  have hsub := antitone_nat_of_succ_le
    (f := fun n => (w n).cylinder) hnest
  refine ⟨fun j => (w (j+1)).extend j,?_⟩
  intro n j
  let m := max n (j.val+1)
  have hw := (w m).extend_mem
  let k : Fin (w (j.val+1)).1 := ⟨j.val,(Nat.lt_succ_self j.val).trans_le (hle _)⟩
  have h₁ := (hsub (le_max_left n (j.val+1)) hw) j
  have h₂ := (hsub (le_max_right n (j.val+1)) hw) k
  exact ((w (j.val+1)).extend_mem k).trans (h₂.symm.trans h₁)

namespace PairReader

variable {N : Type*} {I : PrintedIdeal N} (R : PairReader I)

/-- Theorem 7 on the binary type, after the root survives the
countable decomposition. The ordered recursion makes u injective. -/
theorem gap_injection_of_uncovered [Countable N] (h : ¬ R.Covered univ) :
    ∃ u, IsGapInjection I u := by
  let s : BaireWord := BaireWord.take (fun _ => 0) 0
  have hs : s.cylinder = univ := eq_univ_of_forall (fun _ j => Fin.elim0 j)
  let root : R.Node := ⟨s,by rwa [hs]⟩
  obtain ⟨u,v,hu,_,hv⟩ := binary_fresh_recursion root R.Splits R.split_node
  have ext (s t : BinNode) (hp : s <+: t) :
      (v s).val.1 ≤ (v t).val.1 ∧ (v t).val.cylinder ⊆ (v s).val.cylinder := by
    obtain ⟨r,rfl⟩ := hp
    induction r generalizing s with
    | nil => simp
    | cons i r ih =>
      rw [← List.singleton_append,← List.append_assoc]
      obtain ⟨hl,hn⟩ := ih (s ++ [i])
      exact ⟨(hv s i).1.le.trans hl,hn.trans (hv s i).2.1⟩
  refine ⟨u,hu,?_⟩
  intro i t ht
  let w := fun n => (v (t n)).val
  have hnext (n : ℕ) := ext (t n ++ [i]) (t (n+1)) (ht n)
  obtain ⟨z,hz⟩ := nested_baire_limit w
    (fun n => (hv (t n) i).1.trans_le (hnext n).1)
    (fun n => (hnext n).2.trans (hv (t n) i).2.1)
  refine (gapSide I i).subset_mem ?_ (R.member i z)
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  exact (hv (t n) i).2.2 z ((hnext n).2 (hz (n+1)))

end PairReader

/-- Lines 701–720. No gap-dichotomy hypothesis is required. -/
theorem printed_1853_binary_gap {N : Type*} [Countable N] (I : PrintedIdeal N)
    (hF : IsFrechet I) (ha : AnalyticSet (analyticIdealCodes I))
    (hb : AnalyticSet (analyticIdealCodes (polar I))) (hn : ¬ IsCountablySeparated I) :
    ∃ u : List Bool → N, Injective u ∧
      ∀ i s, IsBinaryChain i s → u '' range s ∈ (gapSide I i).carrier := by
  obtain ⟨R⟩ := pairReader_of_analytic I ha hb
  exact R.gap_injection_of_uncovered (fun hc => hn (R.covered_univ_implies_separation hF hc))

#print axioms nested_baire_limit
#print axioms PairReader.gap_injection_of_uncovered
#print axioms printed_1853_binary_gap

end InvariantsUniversality.Return.CountableSeparation
