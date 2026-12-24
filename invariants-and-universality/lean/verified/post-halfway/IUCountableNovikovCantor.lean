import IUCountableNovikovJointTree

open Set Function Filter MeasureTheory Ordinal Order Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.CountableNovikov
open PrimeExtension PrimeChain

variable {A : ℕ→Set Cantor}

/-- Lowering the rank at one successor lets all currently opened witness
rows extend simultaneously. Unopened rows keep their empty prefix. -/
theorem jointRecord_survives_of_local (T : ∀ j,AnalyticWitnessTree (A j))
    (b : Ordinal.{0}) (u : List ℕ) (x : Cantor)
    (hx : x∈jointParameterBody T u)
    (localSurvival : ∀ j,leafSurvives b {v | x∈(T j).node v} (jointLocalPath j u)) :
    leafSurvives b (jointRecordTree T) u := by
  revert u x
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro u x hx L
    rw [leafSurvives]
    refine ⟨⟨x,hx⟩,?_⟩
    intro d hd
    have reading (j : Fin (u.length+1)) :
        ∃ k : ℕ,leafSurvives d {v | x∈(T j.val).node v} (k::jointLocalPath j.val u) := by
      have p := L j.val
      rw [leafSurvives] at p
      exact p.2 d hd
    choose k hk using reading
    let z := Encodable.encode k
    have next (j : ℕ) :
        leafSurvives d {v | x∈(T j).node v} (jointLocalPath j (z::u)) := by
      rw [jointLocalPath]
      split_ifs with h
      · rw [show jointDigit u.length j z = k ⟨j,Nat.lt_succ_of_le h⟩ from jointDigit_encode _ _ h k]
        exact hk ⟨j,Nat.lt_succ_of_le h⟩
      · exact (L j).mono_rank hd.le
    have nextBody : x∈jointParameterBody T (z::u) := by
      intro m j
      cases m with
      | zero => exact (next j).mem
      | succ m => exact hx m j
    exact ⟨z,ih d hd (z::u) x nextBody next⟩

theorem countable_analytic_novikov_cantor (A : ℕ→Set Cantor)
    (analytic : ∀ j,AnalyticSet (A j)) (no : (⋂ j,A j)=∅) :
    ∃ B : ℕ→Set Cantor,(∀ j,MeasurableSet (B j)) ∧ (∀ j,A j⊆B j) ∧ (⋂ j,B j)=∅ := by
  let T (j : ℕ) := (analyticWitnessTree (analytic j)).some
  obtain ⟨b,hb⟩ := some_countable_pruning_distinguishes.mp (jointRecordTree_no_branch T no)
  let B (j : ℕ) := (T j).survived b []
  refine ⟨B,fun j=>(T j).survived_borel b [],?_,?_⟩
  · intro j x hx
    obtain ⟨q,hq⟩ := ((T j).actual x).mp hx
    exact branch_survives_all (S:={v | x∈(T j).node v}) hq b.val 0
  · apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h (j : ℕ) : leafSurvives b.val {v | x∈(T j).node v} [] := mem_iInter.mp hx j
    exact hb (jointRecord_survives_of_local T b.val [] x
      (fun k j=>by
        have hh : x∈(T j).node [] := (h j).mem
        simpa only [List.drop_nil,jointLocalPath] using hh) (fun j=>h j))

end InvariantsUniversality.CountableNovikov
