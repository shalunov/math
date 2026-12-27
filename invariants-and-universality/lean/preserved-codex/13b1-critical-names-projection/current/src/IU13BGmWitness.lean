import IU13BGmClosed

/-! For a single closed projection, let the first two natural entries
of a Baire witness also name a possible pair of invalidating nodes.
The branch alternative still uses the entire unshifted witness. -/
namespace IU13B.ModelBT.Wadge
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}
variable {S H U V i n m x e u v x' e' u' v' : M.obj}
variable {F d W P t A b b' Y f j : M.obj}

theorem first_two (hi : M.mem i M.omega) (hj : M.mem j M.omega) :
    ∃ b, M.Map b M.omega M.omega ∧ M.app b M.empty = i ∧ M.app b M.one = j := by
  obtain ⟨R,r⟩ := M.relate M.omega M.omega (push M.empty (push i (M.env j)))
    (fun s => (s 0 = s 2 → s 1 = s 3) ∧ (¬s 0 = s 2 → s 1 = s 4)) (by int16410)
  change M.Rel M.omega M.omega R (fun n k => (n = M.empty → k = i) ∧
    (¬n = M.empty → k = j)) at r
  obtain ⟨b,q,l⟩ := select r (fun n _ => by
    by_cases h : n = M.empty
    · exact ⟨i,hi,fun _ => rfl,fun m => (m h).elim⟩
    · exact ⟨j,hj,fun m => (h m).elim,fun _ => rfl⟩)
  have hz := M.laws.infinity.1.1
  exact ⟨b,q,(l _ hz).1 rfl,(l _ (M.laws.infinity.1.2 _ hz)).2 (M.succ_ne _)⟩

def violation (M : ZFCModel.{u}) (d x i j : M.obj) :=
  ∃ s t, M.atPair d s i ∧ M.atPair d t j ∧ M.sub s t ∧ M.mem j x ∧ ¬M.mem i x

def witness (M : ZFCModel.{u}) (d x b : M.obj) :=
  violation M d x (M.app b M.empty) (M.app b M.one) ∨ followsTree M M.omega d x b

theorem witness_iff (k : M.Map d F M.omega) (s : WF M F d W) (h : real M x) :
    ¬M.mem x W ↔ ∃ b, M.Map b M.omega M.omega ∧ witness M d x b := by
  rw [tree_test s h]
  constructor
  · rintro (l|⟨b,q,z⟩)
    · obtain ⟨r,t,i,j,_,_,a,u,v,p,n⟩ := invalid l
      obtain ⟨b,q,bi,bj⟩ := first_two (pair_domain k u).2 (pair_domain k v).2
      refine ⟨b,q,.inl ?_⟩
      rw [bi,bj]
      exact ⟨r,t,u,v,a,p,n⟩
    · exact ⟨b,q,.inr z⟩
  · rintro ⟨b,q,⟨r,t,u,v,a,p,n⟩|l⟩
    · exact .inl (fun g => n (g r t _ _ (pair_domain k u).1 (pair_domain k v).1 a u v p))
    · exact .inr ⟨b,q,l⟩

theorem witness_closed (w : words M F) (k : M.Map d F M.omega)
    (q : M.Map b M.omega M.omega) (bad : ¬witness M d x b) :
    ∃ n i, M.mem n M.omega ∧ M.mem i M.omega ∧ ∀ y b', same M i x y →
      M.Map b' M.omega M.omega → extendsAt M n b b' → ¬witness M d y b' := by
  obtain ⟨n,i,hn,hi,r⟩ := branch_closed w k q (x := x) (fun h => bad (.inr h))
  have hz := M.laws.infinity.1.1
  have ho := M.laws.infinity.1.2 _ hz
  obtain ⟨m,hm,s,t⟩ := two_lengths hn (M.laws.infinity.1.2 _ ho)
  obtain ⟨a,ha,u,v⟩ := two_lengths (M.laws.infinity.1.2 _ (q.2 _ hz).1)
    (M.laws.infinity.1.2 _ (q.2 _ ho).1)
  obtain ⟨j,hj,l,g⟩ := two_lengths hi ha
  refine ⟨m,j,hm,hj,?_⟩
  intro y b' e q' z f
  rcases f with d'|f'
  · have e₀ := z _ (t _ ((M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl)))))
    have e₁ := z _ (t _ ((M.mem_succ _ _).mpr (.inr rfl)))
    change M.app b M.empty = M.app b' M.empty at e₀
    change M.app b M.one = M.app b' M.one at e₁
    rw [← e₀,← e₁] at d'
    obtain ⟨c,d,p,p',h,a',b''⟩ := d'
    exact bad (.inl ⟨c,d,p,p',h,(e _ (g _ (v _ ((M.mem_succ _ _).mpr (.inr rfl))))).mpr a',
      fun c => b'' ((e _ (g _ (u _ ((M.mem_succ _ _).mpr (.inr rfl))))).mp c)⟩)
  · exact r _ _ (e.restrict l) q' (fun _ h => z _ (s _ h)) f'

end IU13B.ModelBT.Wadge
