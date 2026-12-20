module
public import SKStrict

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
theorem pairing_zero (ps : List (Pair n)) (f : List (Pair n) → ℂ)
    (h : ∀ ss r, MatchLeaf ps ss r → f ss = 0) : pairingSum ps f = 0 := by
  have q := scale_pairing ps f (L := 1) (C := 0) zero_le_one le_rfl
    (fun ss r a => by simp [h ss r a])
  simpa using q

theorem pair_card {qs : List (Pair n)} {e : Pair n} (i : Fin qs.length) (hi : qs[i] = e) :
    (e::qs).toFinset = insert e (qs.eraseIdx i).toFinset := by
  have h : qs.toFinset = insert e (qs.eraseIdx i).toFinset := by
    rw [← List.toFinset_cons,← hi]
    ext a
    rw [List.mem_toFinset,List.mem_toFinset]
    exact (List.getElem_cons_eraseIdx_perm i.isLt).symm.mem_iff
  rw [List.toFinset_cons,h,Finset.insert_idem]

/-- No pairing multiplicity is paid on the top exponent. -/
theorem one_survivor (ps : List (Pair n)) (f : List (Pair n) → ℂ)
    (h : ∀ ss r, MatchLeaf ps ss r → ps.toFinset.card < ss.length + r → f ss = 0) :
    pairingSum ps f = 0 ∨ ∃ ss r, MatchLeaf ps ss r ∧
      ps.toFinset.card = ss.length + r ∧ pairingSum ps f = f ss := by
  match ps with
  | [] => exact Or.inr ⟨[],0,.nil,by simp,by rw [pairingSum]⟩
  | e::qs =>
    rw [pairingSum]
    by_cases he : e ∈ qs
    · have m : (e::qs).toFinset = qs.toFinset := by
        rw [List.toFinset_cons,Finset.insert_eq_of_mem (List.mem_toFinset.mpr he)]
      have z := pairing_zero qs (fun ss => f (e::ss)) (by
        intro ss r a
        apply h _ _ (.single e a)
        rw [m,List.length_cons]
        have := (leaf_counts a).2
        omega)
      obtain ⟨k,hk,hi⟩ := List.mem_iff_getElem.mp he
      let i : Fin qs.length := ⟨k,hk⟩
      have ie : qs[i] = e := hi
      rw [z,add_zero,Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_,if_pos ie]
      · have h' (ss r) (a : MatchLeaf (qs.eraseIdx i) ss r)
            (b : (qs.eraseIdx i).toFinset.card < ss.length+r) : f ss = 0 := by
          apply h ss (r+1) (by rw [← ie];exact .join i a)
          rw [pair_card i ie]
          have := Finset.card_insert_le e (qs.eraseIdx i).toFinset
          omega
        rcases one_survivor (qs.eraseIdx i) f h' with w|⟨ss,r,a,_,w⟩
        · exact Or.inl w
        have b : MatchLeaf (e::qs) ss (r+1) := by rw [← ie];exact .join i a
        by_cases hl : (e::qs).toFinset.card < ss.length+(r+1)
        · exact Or.inl (w.trans (h _ _ b hl))
        exact Or.inr ⟨ss,r+1,b,le_antisymm (leaf_counts b).2 (not_lt.mp hl),w⟩
      · intro j _ hj
        split
        next je =>
          apply pairing_zero
          intro ss r a
          apply h ss (r+1) (by rw [← je];exact .join j a)
          have hm : e ∈ qs.eraseIdx j := List.mem_eraseIdx_iff_getElem.mpr
            ⟨i.val,i.isLt,fun w => hj (Fin.ext w.symm),ie⟩
          rw [pair_card j je,Finset.insert_eq_of_mem (List.mem_toFinset.mpr hm)]
          have := (leaf_counts a).2
          omega
        next => rfl
    · have v (i : Fin qs.length) : ¬qs[i] = e := fun w => he (w ▸ List.getElem_mem _)
      simp only [if_neg (v _),Finset.sum_const_zero,zero_add]
      have m : (e::qs).toFinset.card = qs.toFinset.card+1 := by
        rw [List.toFinset_cons,Finset.card_insert_of_notMem (mt List.mem_toFinset.mp he)]
      have h' (ss r) (a : MatchLeaf qs ss r) (b : qs.toFinset.card < ss.length+r) :
          f (e::ss) = 0 := by
        apply h _ _ (.single e a)
        rw [m,List.length_cons];omega
      rcases one_survivor qs (fun ss => f (e::ss)) h' with w|⟨ss,r,a,b,w⟩
      · exact Or.inl w
      · exact Or.inr ⟨e::ss,r,.single e a,by rw [m,List.length_cons];omega,w⟩
termination_by ps.length
decreasing_by
  all_goals simp only [List.length_cons];try omega
  all_goals exact Nat.lt_succ_of_le (List.length_eraseIdx_le ..)

-- REPORTS
end SK
end
end
#check SK.pairing_zero
#print axioms SK.pairing_zero
#check SK.pair_card
#print axioms SK.pair_card
#check SK.one_survivor
#print axioms SK.one_survivor
