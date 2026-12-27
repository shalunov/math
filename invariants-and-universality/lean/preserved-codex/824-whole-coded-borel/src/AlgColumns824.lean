import AlgBlocks824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {a l k K A b B F U V g t : M.obj}

include h
theorem overlay (nl : nat M l) (bl : blockMap M a b K l A) (mg : M.Map g l M.omega)
    (u : regVec M U) (mf : M.Map F K M.omega) :
    ∃ G, M.Map G K M.omega ∧
      (∀ i, M.mem i l → M.app G (M.app A i) = M.app U (M.app g i)) ∧
      (∀ i, M.mem i K → (M.mem i a ∨ ¬ M.mem i b) → M.app G i = M.app F i) := by
  let P := fun i j => (∃ x y, M.mem x l ∧ M.atPair A x i ∧ M.atPair g x y ∧ M.atPair U y j) ∨
    ((¬∃ x, M.mem x l ∧ M.atPair A x i) ∧ M.atPair F i j)
  have n (i) (e : M.mem i l) : nat M i := by
    exact (h.fmap bl.1 ((bl.1.2 _ (h.lt_nat nl e)).2)).1
  have eq (i x) (m : M.mem x l) (v : M.atPair A x i) (j) (w : P i j) :
      j = M.app U (M.app g x) := by
    rcases w with ⟨x',y,m',v',z,d⟩|⟨u',_⟩
    · obtain rfl := bl.2.2.2 x x' m m' ((h.fmap bl.1 v).2.trans (h.fmap bl.1 v').2.symm)
      rw [(h.fmap mg z).2,(h.fmap u d).2]
    · exact False.elim (u' ⟨_,m,v⟩)
  obtain ⟨G,s,w⟩ := h.tabulate (D := K) (Y := M.omega) P
    (either (someQ (someQ (both (.mem 1 5) (both (cell 6 1 4)
      (both (cell 7 1 0) (cell 8 0 2)))))) (both (neg (someQ (both (.mem 0 4) (cell 5 0 3))))
      (cell 7 2 0))) (push l (push A (push g (push U fun _ => F)))) (by
      intro _ _ _ _
      simp only [either_ok,some_ok,both_ok,mem_ok,cell_ok _ h,neg_ok,push,P]) (by
      intro i mi
      by_cases d : ∃ x, M.mem x l ∧ M.atPair A x i
      · obtain ⟨x,m,v⟩ := d
        have l' := mg.2 x m
        exact ⟨_,(u.2 _ l'.1).1,.inl ⟨x,_,m,v,l'.2,(u.2 _ l'.1).2⟩,eq _ _ m v⟩
      exact ⟨_,(mf.2 _ mi).1,.inr ⟨d,(mf.2 _ mi).2⟩,fun _ p =>
        (h.fmap mf (p.resolve_left fun ⟨x,_,m,v,_⟩ => d ⟨x,m,v⟩).2).2.symm⟩)
  refine ⟨G,s,fun i m => eq _ _ m (bl.1.2 _ (n i m)).2 _
    (w _ ((bl.2.1 _ (n i m)).mpr m)),?_⟩
  intro i mi q
  rcases w _ mi with ⟨x,_,m,r,_⟩|⟨_,v⟩
  · rw [← (h.fmap bl.1 r).2] at q
    obtain ⟨d,e⟩ := bl.2.2.1 x m
    exact False.elim (q.elim d fun j => j e)
  exact (h.fmap mf v).2.symm

theorem pad_table (v : M.sub a K) (mf : M.Map F a M.omega) :
    ∃ G, M.Map G K M.omega ∧ ∀ i, M.mem i a → M.app G i = M.app F i := by
  let P := fun i j => (M.mem i a ∧ M.atPair F i j) ∨ (¬M.mem i a ∧ j = M.empty)
  obtain ⟨G,m,s⟩ := h.tabulate (D := K) (Y := M.omega) P
    (either (both (.mem 2 3) (cell 4 2 0)) (both (neg (.mem 2 3)) (.eq 0 5)))
    (push a (push F fun _ => M.empty)) (by
      intro _ _ _ _
      simp only [either_ok,both_ok,mem_ok,cell_ok _ h,eq_ok,neg_ok,P,push]) (by
      intro i _
      by_cases e : M.mem i a
      · exact ⟨_,(mf.2 _ e).1,.inl ⟨e,(mf.2 _ e).2⟩,
          fun _ p => (h.fmap mf (p.resolve_right fun t => t.1 e).2).2.symm⟩
      exact ⟨_,h.zero_nat,.inr ⟨e,rfl⟩,fun _ p => (p.resolve_left fun t => e t.1).2⟩)
  exact ⟨G,m,fun _ e => (h.fmap mf ((s _ (v _ e)).resolve_right fun r => r.1 e).2).2.symm⟩

theorem twin_column (nl : nat M l) (nk : nat M k) (i : M.sub a b) (j : M.sub b K)
    (left : blockMap M a b K l A) (right : blockMap M b K K k B)
    (mu : regVec M U) (mv : regVec M V)
    (mf : M.Map F a M.omega) (mg : M.Map g l M.omega) (mt : M.Map t k M.omega) :
    ∃ G, M.Map G K M.omega ∧ (∀ x, M.mem x a → M.app G x = M.app F x) ∧
      (∀ x, M.mem x l → M.app G (M.app A x) = M.app U (M.app g x)) ∧
      (∀ x, M.mem x k → M.app G (M.app B x) = M.app V (M.app t x)) := by
  obtain ⟨G,m,e⟩ := pad_table h (K := K) (fun _ u => j _ (i _ u)) mf
  obtain ⟨H,u,w,s⟩ := overlay h nl left mg mu m
  obtain ⟨I,v,r,t'⟩ := overlay h nk right mt mv u
  refine ⟨I,v,fun x p => ?_,fun x p => ?_,r⟩
  · have t₁ := j _ (i _ p)
    rw [t' x t₁ (.inl (i _ p)),s x t₁ (.inl p),e x p]
  · have t₁ := (left.2.2.1 x p).2
    rw [t' _ (j _ t₁) (.inl t₁),w x p]
end Brief824.Degree
