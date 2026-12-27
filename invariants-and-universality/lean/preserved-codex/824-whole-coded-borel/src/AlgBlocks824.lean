import AlgReloc824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {a g l k K A b B : M.obj}
def blockMap (M : Sets.{u}) (a b K l A : M.obj) :=
  regVec M A ∧
    (∀ i, nat M i → (M.mem (M.app A i) K ↔ M.mem i l)) ∧
    (∀ i, M.mem i l → ¬ M.mem (M.app A i) a ∧ M.mem (M.app A i) b) ∧
    (∀ i j, M.mem i l → M.mem j l → M.app A i = M.app A j → i = j)

include h
theorem strict_shift (u : budget M a g) :
    ∀ i, nat M i → ∀ j, M.mem j i → M.mem (M.app g j) (M.app g i) := by
  let p := Run.F.fetch 1 0 (.all (.imp (.mem 0 2) (Run.F.fetch 3 0 (.mem 0 2))))
  refine inductionNat h _ p (fun _ => g) ?_ (fun _ w => False.elim (h.empty_spec _ w)) ?_
  · intro i ni
    simp only [p,Run.F.fetch,some_ok,both_ok,cell_ok _ h,push,h.cell_app u.1 ni,Run.F.exists_at,
      all_ok,imp_ok,mem_ok]
    exact forall_congr' fun j => imp_congr_right fun t => by
      simp only [h.cell_app u.1 (h.lt_nat ni t),Run.F.exists_at]
  intro i ni t j e
  rw [u.2.2 i ni,h.succ_iff]
  rcases (h.succ_iff ..).mp e with rfl|p'
  · exact .inl rfl
  exact .inr (t j p')

theorem shift_low (u : budget M a g) (nl : nat M l) {x : M.obj} (v : M.mem x a) :
    M.mem x (M.app g l) := by
  rcases (h.succ_iff ..).mp (h.zero_le nl) with e|e
  · rwa [← e,u.2.1]
  · rw [← u.2.1] at v
    exact Address.lt_trans h (u.1.2 l nl).1 v (strict_shift h u _ nl _ e)

theorem shift_block (u : budget M a g) (nl : nat M l) (nk : nat M K)
    (v : M.sub (M.app g l) K) :
    ∃ A, blockMap M a (M.app g l) K l A := by
  let P := fun i j => (M.mem i l ∧ M.atPair g i j) ∨ (¬M.mem i l ∧ j = K)
  obtain ⟨U,m,w⟩ := h.tabulate (D := M.omega) (Y := M.omega) P
    (either (both (.mem 2 3) (cell 4 2 0)) (both (neg (.mem 2 3)) (.eq 0 5)))
    (push l (push g fun _ => K)) (by
      intro _ _ _ _
      simp only [either_ok,both_ok,mem_ok,cell_ok _ h,eq_ok,neg_ok,P,push]) (by
      intro i ni
      by_cases e : M.mem i l
      · exact ⟨_,(u.1.2 _ ni).1,.inl ⟨e,(u.1.2 _ ni).2⟩,
          fun _ p => (h.fmap u.1 (p.resolve_right fun t => t.1 e).2).2.symm⟩
      exact ⟨K,nk,.inr ⟨e,rfl⟩,fun _ p => (p.resolve_left fun t => e t.1).2⟩)
  have f (i) (il : M.mem i l) : M.app g i = M.app U i :=
    (h.fmap u.1 ((w _ (h.lt_nat nl il)).resolve_right fun t => t.1 il).2).2
  refine ⟨U,m,?_,?_,?_⟩
  · intro i ni
    rcases w i ni with ⟨t,_⟩|⟨t,r⟩
    · rw [← f i t]
      exact iff_of_true (v _ (strict_shift h u l nl i t)) t
    rw [r]
    exact iff_of_false (h.no_loop _) t
  · intro i t
    rw [← f i t]
    exact ⟨fun b' => h.no_loop _ (shift_low h u (h.lt_nat nl t) b'),strict_shift h u l nl i t⟩
  intro i j s t e
  rw [← f i s,← f j t] at e
  have ni := h.lt_nat nl s
  have nj := h.lt_nat nl t
  rcases h.omega_ord.2.2 _ _ ni nj with r|r|r
  · exact r
  · exact False.elim (h.no_loop _ (e ▸ strict_shift h u j nj i r : M.mem (M.app g j) (M.app g j)))
  · exact False.elim (h.no_loop _ (e ▸ strict_shift h u i ni j r : M.mem (M.app g j) (M.app g j)))

theorem both_blocks (na : nat M a) (nl : nat M l) (nk : nat M k) :
    ∃ b K A B, nat M K ∧ M.sub a b ∧ M.sub b K ∧
      blockMap M a b K l A ∧ blockMap M b K K k B := by
  obtain ⟨g,u⟩ := budget_exists h na
  obtain ⟨j,v⟩ := budget_exists h (u.1.2 l nl).1
  have m := (v.1.2 k nk).1
  obtain ⟨A,i⟩ := shift_block h u nl m (fun _ => shift_low h v nk)
  obtain ⟨B,t⟩ := shift_block h v nk m (fun _ => id)
  exact ⟨_,_,A,B,m,fun _ => shift_low h u nl,fun _ => shift_low h v nk,i,t⟩
end Brief824.Degree
