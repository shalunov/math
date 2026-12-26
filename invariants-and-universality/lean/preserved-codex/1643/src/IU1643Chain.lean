import IU1643Density

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors
noncomputable section
open scoped Classical

def Compatible (D : Book) (p q : P) := ∃ r, Ext D ⊤ r p ∧ Ext D ⊤ r q

def Amalgam (p q : Cell) : Cell :=
  ⟨if p = 0 then q.stem else p.stem, p.guards ∪ q.guards⟩

theorem amalgamate (D : Book) (p q : P)
    (h : ∀ i ∈ p.support, i ∈ q.support → (p i).stem = (q i).stem) :
    Compatible D p q := by
  let f (i : I) := Amalgam (p i) (q i)
  have s (i : I) (hi : f i ≠ 0) : i ∈ p.support ∪ q.support := by
    by_contra n
    simp only [Finset.mem_union,Finsupp.mem_support_iff,not_or,not_not] at n
    apply hi
    simp [f,n.1,n.2,Amalgam, show (0 : Cell) = ⟨[],∅⟩ from rfl]
  let r := Finsupp.onFinset _ _ s
  have e (i : I) : r i = Amalgam (p i) (q i) := rfl
  refine ⟨r,ext_iff.mpr (fun i _ => ?_),ext_iff.mpr (fun i _ => ?_)⟩
  · by_cases hp : p i = 0
    · rw [hp]; exact move_zero ..
    rw [e]
    simp only [Amalgam, ite_eq_right hp]
    exact ⟨Finset.subset_union_left,le_rfl,fun _ _ => rfl,
      fun _ _ _ _ x y => False.elim (y.not_ge x)⟩
  · by_cases hq : q i = 0
    · rw [hq]; exact move_zero ..
    have st : (r i).stem = (q i).stem := by
      rw [e]
      simp only [Amalgam]
      split
      · rfl
      · next hn => exact h i (Finsupp.mem_support_iff.mpr hn) (Finsupp.mem_support_iff.mpr hq)
    unfold Move
    rw [st]
    exact ⟨Finset.subset_union_right,le_rfl,fun _ _ => rfl,
      fun _ _ _ _ x y => False.elim (y.not_ge x)⟩

/-- On each fiber fixing a coordinate and its stem, that coordinate
can be discarded from every support without losing any disagreement. -/
theorem stem_count (n : ℕ) (S : Set P) (u : P → Finset I)
    (size : ∀ p ∈ S, (u p).card ≤ n)
    (diff : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      ∃ i ∈ u p, i ∈ u q ∧ (p i).stem ≠ (q i).stem) : S.Countable := by
  induction n using Nat.strong_induction_on generalizing S u with
  | h n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
    · exact Set.countable_empty
    let part (i : I) (l : List ℕ) : Set P := {q | q ∈ S ∧ i ∈ u q ∧ (q i).stem = l}
    have step (i : I) (hi : i ∈ u p) (l : List ℕ) : (part i l).Countable := by
      have hn := (Finset.card_pos.mpr ⟨i,hi⟩).trans_le (size p hp)
      refine ih (n-1) (by omega) _ (fun q => (u q).erase i) ?_ ?_
      · intro q hq
        have hlt := (Finset.card_erase_lt_of_mem hq.2.1).trans_le (size q hq.1)
        exact Nat.le_sub_one_of_lt hlt
      intro q hq r hr e
      obtain ⟨j,a,b,v⟩ := diff _ hq.1 _ hr.1 e
      have hj : j ≠ i := by
        rintro rfl
        exact v (hq.2.2.trans hr.2.2.symm)
      exact ⟨j,Finset.mem_erase.mpr ⟨hj,a⟩,Finset.mem_erase.mpr ⟨hj,b⟩,v⟩
    have hc : (⋃ i ∈ (u p : Set I), ⋃ l, part i l).Countable :=
      (u p).countable_toSet.biUnion fun i hi => Set.countable_iUnion (step i hi)
    refine (hc.insert p).mono fun q hq => ?_
    by_cases e : q = p
    · exact Or.inl e
    obtain ⟨i,a,b,_⟩ := diff _ hp _ hq (Ne.symm e)
    exact Or.inr (Set.mem_biUnion a (Set.mem_iUnion.mpr ⟨_,hq,b,rfl⟩))

theorem ccc (D : Book) (S : Set P)
    (h : S.Pairwise fun p q => ¬ Compatible D p q) : S.Countable := by
  let slice (n : ℕ) : Set P := {p | p ∈ S ∧ p.support.card ≤ n}
  have step (n : ℕ) : (slice n).Countable := by
    refine stem_count n _ (fun p => p.support) (fun _ hp => hp.2) ?_
    intro p hp q hq ne
    by_contra! ht
    exact h hp.1 hq.1 ne (amalgamate D p q ht)
  exact (Set.countable_iUnion (t := slice) step).mono fun p hp => (Set.mem_iUnion (s := slice)).mpr ⟨p.support.card,hp,le_rfl⟩

end
end InvariantsUniversality.FixedMoving.Iteration
