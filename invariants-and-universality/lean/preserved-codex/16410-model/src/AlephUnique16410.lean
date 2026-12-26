import CohenConstructor16410

/-! Uniqueness of the initial ordinal selected by the public IsAleph
predicate, using the least disagreement of two internal enumerations. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {a b c : M.obj}

theorem compare_ord (u : M.Ordinal a) (v : M.Ordinal b) :
    a = b ∨ M.mem a b ∨ M.mem b a := by
  rcases ord_compare u v with p|p
  · rcases ord_compare v u with q|q
    · exact .inl (M.laws.ext a b fun x => ⟨q x,p x⟩)
    · exact .inr (.inr q)
  · exact .inr (.inl p)

theorem next_unique (u : M.Next a b) (v : M.Next a c) : b = c := by
  rcases u.2.2 _ v.1 v.2.1 with e|e
  · exact e
  rcases v.2.2 _ u.1 u.2.1 with t|t
  · exact t.symm
  exact (not_self M _ (v.1.1.1 _ e _ t)).elim

theorem aleph_unique (o : M.Ordinal a) (u : M.IsAleph a b) (v : M.IsAleph a c) :
    b = c := by
  obtain ⟨ib,f,hf,p,r⟩ := u
  obtain ⟨ic,g,hg,q,s⟩ := v
  have agree (x) (hx : M.mem x a) : M.app f x = M.app g x := by
    apply Classical.byContradiction
    intro no
    obtain ⟨D,hD⟩ := M.cut a (push f (M.env g))
      (fun t => ∃ y z, M.atPair (t 1) (t 0) y ∧ M.atPair (t 2) (t 0) z ∧ ¬y = z)
      (by sets16410)
    change ∀ i, M.mem i D ↔ M.mem i a ∧ ∃ y z, M.atPair f i y ∧ M.atPair g i z ∧ ¬y = z at hD
    have bad (i) (hi : M.mem i a) (e : M.app f i ≠ M.app g i) :=
      (hD _).mpr ⟨hi,_,_,(hf.2 i hi).2,(hg.2 i hi).2,e⟩
    obtain ⟨i,hi,min⟩ := M.laws.foundation D (nonempty_set (bad x hx no))
    obtain ⟨ia,y,z,fy,gz,ne⟩ := (hD _).mp hi
    have ey := map_at hf fy
    have ez := map_at hg gz
    subst y z
    have first (j) (t : M.mem j i) : M.app f j = M.app g j :=
      Classical.byContradiction fun n => min _ t (bad _ (o.1 _ ia _ t) n)
    obtain ⟨fb,fi⟩ := (r _).mpr ⟨i,ia,rfl⟩
    obtain ⟨gc,gi⟩ := (s _).mpr ⟨i,ia,rfl⟩
    rcases compare_ord fi.1.1 gi.1.1 with t|t|t
    · exact ne t
    · obtain ⟨j,hj,e⟩ := (s _).mp ⟨ic.1.1.1 _ gc _ t,fi⟩
      have lt := (q _ _ hj ia).mpr (e.symm ▸ t)
      have l := (p _ _ hj ia).mp lt
      rw [first _ lt,e] at l
      exact not_self M _ l
    · obtain ⟨j,hj,e⟩ := (r _).mp ⟨ib.1.1.1 _ fb _ t,gi⟩
      have lt := (p _ _ hj ia).mpr (e.symm ▸ t)
      have l := (q _ _ hj ia).mp lt
      rw [← first _ lt,e] at l
      exact not_self M _ l
  rcases compare_ord ib.1.1 ic.1.1 with e|e|e
  · exact e
  · obtain ⟨i,hi,t⟩ := (s _).mp ⟨e,ib⟩
    exact (not_self M b (((agree _ hi).trans t) ▸ (hf.2 _ hi).1)).elim
  · obtain ⟨i,hi,t⟩ := (r _).mp ⟨e,ic⟩
    exact (not_self M c (((agree _ hi).symm.trans t) ▸ (hg.2 _ hi).1)).elim

end IU16410.ZFCModel
