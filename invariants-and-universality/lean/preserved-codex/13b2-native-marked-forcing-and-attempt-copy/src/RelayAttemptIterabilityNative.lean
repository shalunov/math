import RelayAttemptBranchRebaseNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

private theorem no_self (M : ZFCModel.{0}) (x : M.obj) : ¬ M.mem x x := by
  intro xx
  have sx : M.mem x (M.singleton x) := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  obtain ⟨y,ys,h⟩ := M.laws.foundation _ (nonempty_set sx)
  have eq : y = x := ((M.laws.pair_spec _ _ _).mp ys).elim id id
  exact h _ (eq.symm ▸ xx) sx

theorem strictly_growing_internal_path_cofinal {P : M.obj}
    (pm : M.Map P M.omega M.omega) (base : M.app P M.empty = M.empty)
    (grow : ∀ k, M.mem k M.omega → M.mem (M.app P k) (M.app P (M.succ k))) :
    ∀ k, M.mem k M.omega → StageLE M k (M.app P k) := by
  have run : ∀ k, M.mem k M.omega → ∀ a, M.atPair P k a → StageLE M k a := by
    refine M.induct (M.env P) (fun q => ∀ a, M.atPair (q 1) (q 0) a → StageLE M (q 0) a)
      (by unfold StageLE; sets16410) ?_ ?_
    · intro a p
      exact .inl (base.symm.trans (map_at pm p))
    · intro k kw ih b p
      rw [← map_at pm p]
      have h := ih _ (pm.2 _ kw).2
      change StageLE M k (M.app P k) at h
      have gw := grow _ kw
      have sw := M.laws.infinity.1.2 _ kw
      have bw := (pm.2 _ sw).1
      have kb : M.mem k (M.app P (M.succ k)) := h.elim (fun e => Eq.mp (congrArg (fun t => M.mem t (M.app P (M.succ k))) e.symm) gw)
        (fun lt => (ord_mem M.omega_ord bw).1 _ gw _ lt)
      have ob := ord_mem M.omega_ord bw
      rcases ord_compare (ordinal_succ_native (ord_mem M.omega_ord kw)) ob with sub|lt
      · rcases ord_compare ob (ordinal_succ_native (ord_mem M.omega_ord kw)) with rev|gt
        · exact .inl (M.laws.ext _ _ (fun x => ⟨rev x,sub x⟩))
        · rcases (M.mem_succ _ _).mp gt with p|e
          · exact (no_self _ _ ((ord_mem M.omega_ord kw).1 _ p _ kb)).elim
          · exact (no_self _ _ (e ▸ kb)).elim
      · exact .inr lt
  exact fun k kw => run _ kw _ (pm.2 _ kw).2

theorem actual_attempt_branch_transitive_limit {O E J π Q R μ S U L A F : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (forward : ∀ i j, M.atPair O i j → M.mem i j)
    (r : ∀ X, M.mem X R → ActualAttemptNode M M.omega M.empty O E J π Q X)
    (m : ∀ X Y, M.mem X R → M.mem Y R → (M.atPair μ X Y ↔ ActualAttemptExtends M X Y))
    (sm : M.Map S M.omega R) (b : ∀ n, M.mem n M.omega →
      M.atPair μ (M.app S (M.succ n)) (M.app S n))
    (lm : M.Map L M.omega U) (em : ∀ i, M.mem i M.omega →
      ∃ e, M.atPair E i e ∧ M.Map e M.omega (M.app L i) ∧ M.Onto e M.omega (M.app L i))
    (ef : ∀ i e e', M.atPair E i e → M.atPair E i e' → e = e')
    (ac : ∀ i, M.mem i M.omega → M.sub (M.app L i) A) :
    ∃ P L' J' B D f ν T c K, M.Map P M.omega M.omega ∧
      M.app P M.empty = M.empty ∧
      (∀ n, M.mem n M.omega → StageLE M n (M.app P n)) ∧
      (∀ k l, M.mem l M.omega → M.mem k l → M.atPair O (M.app P k) (M.app P l)) ∧
      (∀ n, M.mem n M.omega → M.app L' n = M.app L (M.app P n)) ∧
      ActualElementaryDiagram M L' J' ∧
      (∀ p, M.mem p B ↔ RawStagePoint M L' p) ∧ M.Map f B D ∧ M.Onto f B D ∧
      (∀ i k x y, M.mem i M.omega → M.mem k M.omega →
        M.mem x (M.app L' i) → M.mem y (M.app L' k) →
        (M.atPair ν (M.app f (M.ordered i x)) (M.app f (M.ordered k y)) ↔
          LimitEvent M L' J' false i x k y)) ∧
      M.Map c D T ∧ M.Onto c D T ∧ M.InjOn c D ∧ M.isTrans T ∧
      (∀ x y, M.mem x D → M.mem y D → (M.atPair ν x y ↔ M.mem (M.app c x) (M.app c y))) ∧
      M.Map K D Q ∧ M.InjOn K D ∧
      (∀ x y, M.mem x D → M.mem y D → (M.atPair ν x y ↔ M.mem (M.app K x) (M.app K y))) ∧
      (∀ x, M.mem x (M.app L M.empty) →
        M.atPair π x (M.app K (M.app f (M.ordered M.empty x)))) := by
  obtain ⟨P,C,G,pm,base,legal,gm,ga,gc,root⟩ := actual_attempt_branch_copy r m sm b lm em ef ac
  obtain ⟨L',J',l'm,lv,d,copy⟩ := actual_attempt_branch_rebase orig lm pm legal gm ga gc
  have bd : ∀ i, M.mem i M.omega → M.sub (M.app L' i) A := by
    intro i iw
    rw [lv _ iw]
    exact ac _ (pm.2 _ iw).1
  obtain ⟨B,D,f,ν,raw,fm,fo,eq,ev⟩ := actual_internal_direct_limit d ⟨_,l'm⟩ bd
  obtain ⟨T,c,cm,co,ci,tr,sense⟩ := membership_branch_copy_actual_collapse copy d raw fm fo eq ev
  obtain ⟨K,km,ki,mount,reads⟩ := membership_branch_copy_mount copy d raw fm fo eq ev
  refine ⟨P,L',J',B,D,f,ν,T,c,K,pm,base,?_,legal,lv,d,raw,fm,fo,ev,cm,co,ci,tr,sense,km,ki,reads,?_⟩
  · exact strictly_growing_internal_path_cofinal pm base
      (fun k kw => forward _ _ (legal _ _ (M.laws.infinity.1.2 _ kw) (at_top _ _)))
  · intro x xl
    have ew := M.laws.infinity.1.1
    have xl' : M.mem x (M.app L' M.empty) := by rwa [lv _ ew,base]
    rw [mount _ _ ew xl']
    exact root _ ((ga _ ew).1.map.2 _ (base.symm ▸ xl)).2

end IU13B2.Dyadic.InternalTree.Loom
