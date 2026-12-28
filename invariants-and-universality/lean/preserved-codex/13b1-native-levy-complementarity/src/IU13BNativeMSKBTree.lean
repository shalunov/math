import IU13BNativeMSKB

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem kb_trichotomy {i j a b D : M.obj}
    (hi : M.mem i M.omega) (hj : M.mem j M.omega)
    (ma : M.Map a i D) (mb : M.Map b j D) (o : M.Ordinal D) :
    a = b ∨ KBLt M i a j b ∨ KBLt M j b i a := by
  classical
  have it := M.omega_ord.2.1 _ hi
  have jt := M.omega_ord.2.1 _ hj
  have sub_of le' : le' = i ∨ M.mem le' i → M.sub le' i := fun p =>
    p.elim (fun e => e.symm ▸ (fun _ h => h)) (fun e => it _ e)
  have comp (d) (di : M.mem d i) (dj : M.mem d j)
      (p : WordAgree M d a b) (ne : M.app a d ≠ M.app b d) :
      KBLt M i a j b ∨ KBLt M j b i a := by
    rcases o.2.2 _ _ (ma.2 _ di).1 (mb.2 _ dj).1 with e|e|e
    · exact (ne e).elim
    · exact .inl (.inr ⟨d,di,dj,p,e⟩)
    · exact .inr (.inr ⟨d,dj,di,fun u hu => (p _ hu).symm,e⟩)
  rcases M.omega_ord.2.2 _ _ hi hj with e|e|e
  · subst j
    by_cases h : WordAgree M i a b
    · exact .inl (model_word_eq_of_eval ma mb h)
    · obtain ⟨d,dw,p,ne⟩ := first_word_mismatch it ma mb (fun _ h => h) h
      exact .inr (comp _ dw dw p ne)
  · by_cases h : WordAgree M i a b
    · exact .inr (.inr (.inl ⟨e,fun u hu => (h _ hu).symm⟩))
    · obtain ⟨d,dw,p,ne⟩ := first_word_mismatch it ma mb (jt _ e) h
      exact .inr (comp _ dw (jt _ e _ dw) p ne)
  · by_cases h : WordAgree M j b a
    · exact .inr (.inl (.inl ⟨e,fun u hu => (h _ hu).symm⟩))
    · obtain ⟨d,dw,p,ne⟩ := first_word_mismatch jt mb ma (sub_of _ (.inr e)) h
      exact .inr (comp _ (it _ e _ dw) dw (fun u hu => (p _ hu).symm) (Ne.symm ne))

def KBLtWord (M : ZFCModel.{0}) (a b : M.obj) :=
  ∃ i j, M.mem i M.omega ∧ M.mem j M.omega ∧
    M.Map a i M.omega ∧ M.Map b j M.omega ∧ KBLt M i a j b

theorem word_length_unique {a i j D : M.obj} (ai : M.Map a i D) (aj : M.Map a j D) : i = j :=
  M.laws.ext _ _ (fun _ => ⟨fun h => (pair_domain aj (ai.2 _ h).2).1,
    fun h => (pair_domain ai (aj.2 _ h).2).1⟩)

theorem kb_word_prefix {a b i j : M.obj} (hi : M.mem i M.omega) (hj : M.mem j M.omega)
    (ma : M.Map a i M.omega) (mb : M.Map b j M.omega)
    (p : M.sub b a) (ne : b ≠ a) : KBLtWord M a b := by
  have sub : M.sub j i := fun u uj => (pair_domain ma (p _ (mb.2 _ uj).2)).1
  have eq u (uj : M.mem u j) : M.app a u = M.app b u := map_at ma (p _ (mb.2 _ uj).2)
  have ji : M.mem j i := by
    rcases M.omega_ord.2.2 _ _ hj hi with e|e|e
    · subst j
      exact (ne (model_word_eq_of_eval ma mb eq).symm).elim
    · exact e
    · exact (not_self M _ (sub _ e)).elim
  exact ⟨i,j,hi,hj,ma,mb,.inl ⟨ji,eq⟩⟩

end IU13B1.Large
