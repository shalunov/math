import IU13BNativeMSRawKB

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem kb_next_nonincrease {n i j a b w : M.obj} (nw : M.mem n M.omega)
    (iw : M.mem i M.omega) (_jw : M.mem j M.omega)
    (ma : M.Map a i M.omega) (mb : M.Map b j M.omega) (mw : M.Map w n M.omega)
    (_ni : M.mem n i) (nj : M.mem n j) (wa : M.sub w a) (wb : M.sub w b)
    (e : KBLtWord M a b) :
    M.app a n = M.app b n ∨ M.mem (M.app a n) (M.app b n) := by
  obtain ⟨i',j',_,_,ma',mb',h⟩ := e
  obtain rfl := word_length_unique ma ma'
  obtain rfl := word_length_unique mb mb'
  have eq u (un : M.mem u n) : M.app a u = M.app b u :=
    (map_at ma (wa _ (mw.2 _ un).2)).trans (map_at mb (wb _ (mw.2 _ un).2)).symm
  rcases h with ⟨_,p⟩|⟨d,di,_,p,q⟩
  · exact .inl (p _ nj)
  · rcases M.omega_ord.2.2 _ _ (M.omega_ord.1 _ iw _ di) nw with e|e|e
    · exact .inr (e ▸ q)
    · exact (not_self M _ ((eq _ e) ▸ q)).elim
    · exact .inl (p _ e)

theorem kb_common_prefix_has_next {n i j a b w : M.obj} (nw : M.mem n M.omega)
    (iw : M.mem i M.omega) (jw : M.mem j M.omega)
    (ma : M.Map a i M.omega) (mb : M.Map b j M.omega) (mw : M.Map w n M.omega)
    (wa : M.sub w a) (wb : M.sub w b) (e : KBLtWord M a b) : M.mem n i := by
  have ni : M.sub n i := fun u un => (pair_domain ma (wa _ (mw.2 _ un).2)).1
  rcases M.omega_ord.2.2 _ _ nw iw with eq|lt|lt
  · subst i
    have wa' : a = w := model_word_eq_of_eval ma mw (fun u hu => map_at ma (wa _ (mw.2 _ hu).2))
    subst a
    by_cases same : b = w
    · subst b
      exact (kb_word_irrefl _ e).elim
    · have back := kb_word_prefix jw nw mb mw wb (Ne.symm same)
      exact (kb_word_irrefl _ (kb_word_trans e back)).elim
  · exact lt
  · exact (not_self M _ (ni _ lt)).elim

theorem word_append_subset {n i a w t b : M.obj}
    (ma : M.Map a i M.omega) (mw : M.Map w n M.omega)
    (mt : M.Map t (M.succ n) M.omega) (wa : M.sub w a)
    (ni : M.mem n i) (ap : AppendAt M n w b t) (ea : M.app a n = b) : M.sub t a := by
  intro z hz
  obtain ⟨u,y,hu,yw,rfl⟩ := (supportMap_iff.mpr mt).1 _ hz
  rcases (M.mem_succ _ _).mp hu with un|rfl
  · have aw := wa _ (mw.2 _ un).2
    have wt := ap.1 _ (mw.2 _ un).2
    have e := (map_at mt hz).symm.trans (map_at mt wt)
    rw [e]
    exact aw
  · have e := (map_at mt hz).symm.trans (map_at mt ap.2)
    rw [e,←ea]
    exact (ma.2 _ ni).2

end IU13B1.Large
