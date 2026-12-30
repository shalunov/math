import InternalMaps16410

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock
variable {V : ZFCModel.{0}}

/-- In the actual model, swap the final two indices of an internally
finite tuple. This supplies the genuine permutation needed when the
new node is inserted just before the last ordinal parameter. -/
theorem native_rule6_tail_permutation (n : V.obj) :
    ∃ p, V.Map p (V.succ (V.succ n)) (V.succ (V.succ n)) ∧
      V.InjOn p (V.succ (V.succ n)) ∧
      V.Onto p (V.succ (V.succ n)) (V.succ (V.succ n)) ∧
      V.atPair p n (V.succ n) ∧ V.atPair p (V.succ n) n ∧
      ∀ i, V.mem i n → V.atPair p i i := by
  classical
  let a := V.succ n
  let b := V.succ a
  have na : V.mem n a := (V.mem_succ _ _).mpr (.inr rfl)
  have ab : V.mem a b := (V.mem_succ _ _).mpr (.inr rfl)
  have nb : V.mem n b := (V.mem_succ _ _).mpr (.inl na)
  have ne : n ≠ a := by
    intro e
    exact not_self V a ((congrArg (fun x => V.mem x a) e).mp na)
  obtain ⟨p,r⟩ := V.relate b b (push n (V.env a))
    (fun s => (s 0 = s 2 ∧ s 1 = s 3) ∨ (s 0 = s 3 ∧ s 1 = s 2) ∨
      (¬s 0 = s 2 ∧ ¬s 0 = s 3 ∧ s 1 = s 0)) (by sets16410)
  change V.Rel b b p (fun i j => (i = n ∧ j = a) ∨ (i = a ∧ j = n) ∨
      (i ≠ n ∧ i ≠ a ∧ j = i)) at r
  let swap (i : V.obj) := if i = n then a else if i = a then n else i
  have agree (i j : V.obj) : ((i = n ∧ j = a) ∨ (i = a ∧ j = n) ∨
      (i ≠ n ∧ i ≠ a ∧ j = i)) ↔ j = swap i := by
    by_cases h : i = n
    · subst i
      simp [swap, ne]
    by_cases h' : i = a
    · subst i
      simp [swap, h]
    simp [swap, h, h']
  have closed (i : V.obj) (ib : V.mem i b) : V.mem (swap i) b := by
    by_cases h : i = n
    · rw [show swap i = a from ite_eq_left h]
      exact ab
    · by_cases h' : i = a
      · have eq : swap i = n := by simp only [swap, ite_eq_right h, ite_eq_left h']
        rw [eq]
        exact nb
      · have eq : swap i = i := by simp only [swap, ite_eq_right h, ite_eq_right h']
        rw [eq]
        exact ib
  obtain ⟨pm,read⟩ := r.map (by
    intro i ib
    refine ⟨swap i,closed i ib,(agree _ _).mpr rfl,?_⟩
    intro j _ h
    exact (agree _ _).mp h)
  have app (i : V.obj) (ib : V.mem i b) : V.app p i = swap i :=
    (agree _ _).mp (read _ ib)
  have invol (i : V.obj) : swap (swap i) = i := by
    by_cases h : i = n
    · subst i
      simp [swap, ne.symm]
    by_cases h' : i = a
    · subst i
      simp [swap, h]
    simp [swap,h,h']
  refine ⟨p,pm,?_,?_,?_,?_,?_⟩
  · intro i j ib jb eq
    have e : swap i = swap j := (app _ ib).symm.trans (eq.trans (app _ jb))
    simpa only [invol] using congrArg swap e
  · intro j jb
    exact ⟨swap j,closed _ jb,(app _ (closed _ jb)).trans (invol j)⟩
  · exact (r.2 _ _ nb ab).mpr (.inl ⟨rfl,rfl⟩)
  · exact (r.2 _ _ ab nb).mpr (.inr (.inl ⟨rfl,rfl⟩))
  · intro i ni
    have ii : V.mem i a := (V.mem_succ _ _).mpr (.inl ni)
    have ib : V.mem i b := (V.mem_succ _ _).mpr (.inl ii)
    exact (r.2 _ _ ib ib).mpr (.inr (.inr
      ⟨fun e => not_self V n ((congrArg (fun x => V.mem x n) e).mp ni),
        fun e => not_self V a ((congrArg (fun x => V.mem x a) e).mp ii),rfl⟩))

end IU13B1.RankClock
