import InternalMaps16410

/-! The public initial ordinal ω has no injection into any internal
natural number, by internal induction and removal of a point. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable (M : ZFCModel.{u})

theorem remove_last (n : M.obj) (h : M.AtMost M.omega (M.succ n)) :
    M.AtMost M.omega n := by
  obtain ⟨f,hf,hi⟩ := h
  have zero := M.laws.infinity.1.1
  have succ := M.laws.infinity.1.2
  by_cases e : ∃ a, M.mem a M.omega ∧ M.app f a = n
  · obtain ⟨a,ha,ea⟩ := e
    let shift (z : M.obj) := fun y => (z = a ∧ M.atPair f M.empty y) ∨
      (¬z = a ∧ M.atPair f z y)
    obtain ⟨r,hr⟩ := M.relate M.omega n (push a (push f (M.env M.empty)))
      (fun s => ∃ z, z = M.succ (s 0) ∧ ((z = s 2 ∧ M.atPair (s 3) (s 4) (s 1)) ∨
       (¬z = s 2 ∧ M.atPair (s 3) z (s 1)))) (by sets16410)
    change M.Rel M.omega n r (fun x y => ∃ z, z = M.succ x ∧ shift z y) at hr
    have val (x) (hx : M.mem x M.omega) (ne : x ≠ a) : M.mem (M.app f x) n :=
      ((M.mem_succ _ _).mp (hf.2 _ hx).1).elim id
        fun t => (ne (hi _ _ hx ha (t.trans ea.symm))).elim
    apply disjoint_codes hr
    · intro x hx
      by_cases p : M.succ x = a
      · have hne : M.empty ≠ a := by rw [← p]; exact (M.succ_ne x).symm
        exact ⟨_,val _ zero hne,_,rfl,.inl ⟨p,(hf.2 _ zero).2⟩⟩
      · exact ⟨_,val _ (succ _ hx) p,_,rfl,.inr ⟨p,(hf.2 _ (succ _ hx)).2⟩⟩
    · rintro x z y hx hz _ ⟨_,rfl,hx'⟩ ⟨_,rfl,hz'⟩
      rcases hx' with ⟨e1,p⟩|⟨_,p⟩ <;> rcases hz' with ⟨e2,q⟩|⟨_,q⟩
      · exact M.succ_inj hx hz (e1.trans e2.symm)
      · exact (M.succ_ne z (hi _ _ (succ _ hz) zero
          ((map_at hf q).trans (map_at hf p).symm))).elim
      · exact (M.succ_ne x (hi _ _ (succ _ hx) zero
          ((map_at hf p).trans (map_at hf q).symm))).elim
      · exact M.succ_inj hx hz (hi _ _ (succ _ hx) (succ _ hz)
          ((map_at hf p).trans (map_at hf q).symm))
  · refine ⟨f,⟨hf.1,fun x hx => ⟨?_,(hf.2 x hx).2⟩⟩,hi⟩
    exact ((M.mem_succ _ _).mp (hf.2 x hx).1).elim id fun t => (e ⟨x,hx,t⟩).elim

theorem omega_card : M.Card M.omega := by
  have h : ∀ n, M.mem n M.omega → ¬ M.AtMost M.omega n := by
    refine M.induct (M.env M.omega) (fun s => ¬M.AtMost (s 1) (s 0)) (by sets16410) ?_ ?_
    · rintro ⟨f,hf,_⟩
      exact M.laws.empty_spec _ (hf.2 _ M.laws.infinity.1.1).1
    · exact fun n _ ih h => ih (M.remove_last n h)
  refine ⟨M.omega_ord,?_⟩
  rintro n hn ⟨f,hf,i,o⟩
  obtain ⟨g,hg,j,_,_⟩ := inverse hf i o
  exact h n hn ⟨g,hg,j⟩

end IU16410.ZFCModel
