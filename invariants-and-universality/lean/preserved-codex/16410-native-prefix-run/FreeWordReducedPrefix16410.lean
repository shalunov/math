import FreeWordRunJoin16410

/-! Exact readback of a reduced initial segment from the existing
normalizer. The source word beyond the segment is unrestricted. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7100000
set_option maxRecDepth 6000

namespace IU16410.FreeWord
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

private def PrefixAt (M : ZFCModel.{0}) (A l u bound i : M.obj) : Prop :=
  M.mem i bound → ∃ g, M.Map g i A ∧ Prefix M g l ∧
    ∃ z, z = M.ordered i g ∧ M.atPair u i z

private theorem dPrefixAt (M : ZFCModel.{0}) (A l u bound i : Nat) :
    M.D (fun s => PrefixAt M (s A) (s l) (s u) (s bound) (s i)) := by
  unfold PrefixAt
  refine (D.atom M i bound).imp ?_
  apply D.some
  exact (D.graph M 0 (i+1) (A+1)).both ((dPrefix M 0 (l+1)).both
    (D.some ((D.orderedEq M 0 (i+2) 1).both (D.atPair M (u+2) (i+2) 0))))

private theorem before_of_next {i n : M.obj} (hn : M.mem n M.omega)
    (h : M.mem (M.succ i) (M.succ n)) : M.mem i n := by
  have here : M.mem i (M.succ i) := (M.mem_succ _ _).mpr (.inr rfl)
  rcases (M.mem_succ _ _).mp h with before|e
  · exact M.omega_ord.2.1 _ hn _ before _ here
  · exact e ▸ here

/-- At each index in the reduced prefix, the stack is the actual
restriction of the supplied prefix graph, with unchanged entries. -/
theorem reduced_prefix_readback {A W opp word m l n u : M.obj}
    (char : ∀ z, M.mem z W ↔ Code M A M.omega opp z)
    (input : M.Map word m A) (L : M.Map l n A)
    (hm : M.mem m M.omega) (hn : M.mem n M.omega) (sub : M.sub n m)
    (same : ∀ i, M.mem i n → M.app word i = M.app l i)
    (r : Reduced M opp l) (U : NormalScan M W opp word m u) :
    ∀ i, M.mem i (M.succ n) → ∃ g, M.Map g i A ∧ Prefix M g l ∧
      M.app u i = M.ordered i g := by
  have all : ∀ i, M.mem i M.omega → PrefixAt M A l u (M.succ n) i := by
    refine M.induct (push A (push l (push u (M.env (M.succ n)))))
      (fun s => PrefixAt M (s 1) (s 2) (s 3) (s 4) (s 0))
      (dPrefixAt M 1 2 3 4 0) ?_ ?_
    · change PrefixAt M A l u (M.succ n) M.empty
      intro _
      refine ⟨M.empty,empty_map A,fun i a p => (M.laws.empty_spec (M.ordered i a) p).elim,_,rfl,?_⟩
      exact U.start ▸ (U.map.2 _ M.laws.infinity.1.1).2
    · intro i hi ih
      change PrefixAt M A l u (M.succ n) i at ih
      change PrefixAt M A l u (M.succ n) (M.succ i)
      intro next
      have inN := before_of_next hn next
      obtain ⟨g,G,gl,z,ez,pz⟩ := ih ((M.mem_succ _ _).mpr (.inl inN))
      have start : M.app u i = M.ordered i g := (map_at U.map pz).trans ez
      have iS := M.laws.infinity.1.2 _ hi
      obtain ⟨j,h,eh,_,H,_⟩ := (char _).mp (U.map.2 _ iS).1
      have step := U.step input hm (sub _ inN)
      rw [start,eh,same i inN] at step
      rcases step_read.mp step with ⟨eq,_,a,pa,aa⟩|⟨eq,gh,last,_⟩
      · exact (r j i a _ eq (gl _ _ pa) (L.2 _ inN).2 aa).elim
      · subst j
        have hl : Prefix M h l := by
          intro k x px
          rcases (M.mem_succ _ _).mp (pair_domain H px).1 with old|e
          · have p := (G.2 _ old).2
            have ex : M.app g k = x := (map_at H (gh _ _ p)).symm.trans (map_at H px)
            exact ex ▸ (gl _ _ p)
          · subst k
            have ex : M.app l i = x := (map_at H last).symm.trans (map_at H px)
            exact ex ▸ (L.2 _ inN).2
        exact ⟨h,H,hl,_,rfl,eh ▸ (U.map.2 _ iS).2⟩
  intro i hi
  have iW := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ hi
  obtain ⟨g,hg,pre,z,ez,p⟩ := all i iW hi
  exact ⟨g,hg,pre,(map_at U.map p).trans ez⟩

/-- In particular the original reduced prefix is read back literally at
its final index, not merely as an equivalent word. -/
theorem original_reduced_prefix {A W opp word m l n u : M.obj}
    (char : ∀ z, M.mem z W ↔ Code M A M.omega opp z)
    (input : M.Map word m A) (L : M.Map l n A)
    (hm : M.mem m M.omega) (hn : M.mem n M.omega) (sub : M.sub n m)
    (same : ∀ i, M.mem i n → M.app word i = M.app l i)
    (r : Reduced M opp l) (U : NormalScan M W opp word m u) :
    M.app u n = M.ordered n l := by
  obtain ⟨g,G,pre,e⟩ := reduced_prefix_readback char input L hm hn sub same r U n
    ((M.mem_succ _ _).mpr (.inr rfl))
  rw [e,prefix_unique G L L pre (fun _ _ h => h)]

end IU16410.FreeWord
