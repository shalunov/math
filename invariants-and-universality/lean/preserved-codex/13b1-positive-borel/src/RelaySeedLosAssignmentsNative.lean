import RelaySeedLosTupleNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}}

theorem actual_replace_model_coordinate {n A f i a : M.obj}
    (fm : M.Map f n A) (ii : M.mem i n) (aa : M.mem a A) :
    ∃ f', M.Map f' n A ∧ M.app f' i = a ∧
      ∀ j, M.mem j n → j ≠ i → M.app f' j = M.app f j := by
  obtain ⟨g,gg⟩ := M.relate n A (push i (push a (M.env f)))
    (fun q => (q 0 = q 2 ∧ q 1 = q 3) ∨ (q 0 ≠ q 2 ∧ M.atPair (q 4) (q 0) (q 1))) (by sets16410)
  change M.Rel n A g (fun j b => (j = i ∧ b = a) ∨ (j ≠ i ∧ M.atPair f j b)) at gg
  obtain ⟨gm,gr⟩ := gg.map (by
    intro j jj
    by_cases e : j = i
    · exact ⟨a,aa,.inl ⟨e,rfl⟩,fun b _ h => h.elim And.right (fun h => (h.1 e).elim)⟩
    · exact ⟨_,(fm.2 _ jj).1,.inr ⟨e,(fm.2 _ jj).2⟩,
        fun b _ h => h.elim (fun p => (e p.1).elim) (fun p => (map_at fm p.2).symm)⟩)
  exact ⟨g,gm,(gr _ ii).elim And.right (fun h => (h.1 rfl).elim),
    fun j jj ne => (gr _ jj).elim (fun h => (ne h.1).elim) (fun h => (map_at fm h.2).symm)⟩

theorem seed_tuple_read_at {n H D A S d u : M.obj}
    (sm : M.Map S n H) (hs : ∀ f, M.mem f H → M.Map f D A)
    (um : M.Map u n A) (read : SeedTupleRead M S d u) (_dd : M.mem d D) :
    ∀ k, M.mem k n → M.app u k = M.app (M.app S k) d := by
  intro k kk
  have sk := sm.2 _ kk
  obtain ⟨f,kf,df⟩ := (read _ _).mp (um.2 _ kk).2
  rw [← map_at sm kf] at df
  exact (map_at (hs _ sk.1) df).symm

theorem seed_tuple_replacement_matches {n D A H S S' u u' i d h : M.obj}
    (sm : M.Map S n H) (sm' : M.Map S' n H)
    (stock : ∀ f, M.mem f H → M.Map f D A)
    (um : M.Map u n A) (um' : M.Map u' n A)
    (su : SeedTupleRead M S d u) (su' : SeedTupleRead M S' d u')
    (dd : M.mem d D) (ii : M.mem i n)
    (hi : M.app S' i = h)
    (rest : ∀ j, M.mem j n → j ≠ i → M.app S' j = M.app S j) :
    M.app u' i = M.app h d ∧ column M n A u u' i := by
  have a := seed_tuple_read_at sm stock um su dd
  have b := seed_tuple_read_at sm' stock um' su' dd
  refine ⟨(b _ ii).trans (congrArg (fun t => M.app t d) hi),um,um',?_⟩
  intro j jj ne
  rw [a _ jj,b _ jj,rest _ jj ne]

theorem seed_column_equality_from_mark {n A i u v w : M.obj} (_ii : M.mem i n)
    (v' : column M n A u v i) (w' : column M n A u w i)
    (same : M.app v i = M.app w i) : v = w := by
  have full j (jj : M.mem j n) : M.app v j = M.app w j := by
    by_cases e : j = i
    · exact e.symm ▸ same
    · exact (v'.2.2 _ jj e).symm.trans (w'.2.2 _ jj e)
  exact M.laws.ext _ _ (fun t => by
    constructor
    · intro h
      obtain ⟨j,jj,rfl⟩ := v'.2.1.1 _ h
      exact (full _ jj).symm ▸ (w'.2.1.2 _ jj).2
    · intro h
      obtain ⟨j,jj,rfl⟩ := w'.2.1.1 _ h
      exact (full _ jj) ▸ (v'.2.1.2 _ jj).2)

end IU13B2.Dyadic.InternalTree.Loom
