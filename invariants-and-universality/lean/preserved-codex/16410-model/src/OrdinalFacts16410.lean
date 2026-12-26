import ContinuumSize16410

/-! Cardinal representatives and successor room in infinite initial ordinals. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {a b c : M.obj}

theorem refl_bound (M : ZFCModel.{u}) (A : M.obj) : M.AtMost A A := by
  obtain ⟨r,hr⟩ := M.relate A A (M.env A) (fun s => s 0 = s 1) (by sets16410)
  exact disjoint_codes hr (fun x hx => ⟨x,hx,rfl⟩)
    (fun _ _ _ _ _ _ e f => Eq.trans e (Eq.symm f))

theorem sub_bound (h : M.sub a b) : M.AtMost a b := by
  obtain ⟨f,hf,i⟩ := M.refl_bound a
  exact ⟨f,⟨hf.1,fun x hx => ⟨h _ (hf.2 _ hx).1,(hf.2 _ hx).2⟩⟩,i⟩

theorem smaller (h : M.Card b) (ha : M.mem a b) (j : M.AtMost b a) : False :=
  h.2 a ha (antisymm (sub_bound (h.1.1 a ha)) j)

theorem ord_mem (h : M.Ordinal b) (ha : M.mem a b) : M.Ordinal a :=
  ⟨h.2.1 _ ha,fun _ hx => h.2.1 _ (h.1 _ ha _ hx),
    fun _ _ hx hy => h.2.2 _ _ (h.1 _ ha _ hx) (h.1 _ ha _ hy)⟩

theorem sym_bound (h : M.Equinum a b) : M.AtMost b a := by
  obtain ⟨f,hf,i,o⟩ := h
  obtain ⟨g,hg,j,_,_⟩ := inverse hf i o
  exact ⟨g,hg,j⟩

theorem initial (ha : M.Ordinal a) : ∃ d, M.Card d ∧ M.Equinum a d ∧ (d = a ∨ M.mem d a) := by
  obtain ⟨B,hB⟩ := M.cut (M.succ a) (M.env a)
    (fun s => M.Equinum (s 1) (s 0)) (by sets16410)
  change ∀ x, M.mem x B ↔ M.mem x (M.succ a) ∧ M.Equinum a x at hB
  have id := M.refl_bound a
  have h := (hB a).mpr ⟨(M.mem_succ _ _).mpr (.inr rfl),antisymm id id⟩
  obtain ⟨d,hd,minimal⟩ := M.laws.foundation B (nonempty_set h)
  obtain ⟨mem,eq⟩ := (hB d).mp hd
  have le := ((M.mem_succ _ _).mp mem).symm
  have od : M.Ordinal d := le.elim (fun e => e.symm ▸ ha) (ord_mem ha)
  refine ⟨d,⟨od,?_⟩,eq,le⟩
  intro x hx e
  have hx' : M.mem x a := le.elim (fun t => t ▸ hx) fun t => ha.1 _ t _ hx
  exact minimal x hx ((hB x).mpr ⟨(M.mem_succ _ _).mpr (.inl hx'),
    antisymm (trans (small_of_equinum eq) (sym_bound e))
      (trans (small_of_equinum e) (sym_bound eq))⟩)

theorem below_one (h : M.mem a M.omegaOne) : M.AtMost a M.omega := by
  have o := M.laws.omegaOne_spec
  obtain ⟨d,hd,e,le⟩ := initial (ord_mem o.1.1 h)
  have hd' : M.mem d M.omegaOne :=
    le.elim (fun t => t.symm ▸ h) fun t => o.1.1.1 _ h _ t
  rcases o.1.1.2.2 _ _ hd' o.2.1 with t|t|t
  · exact t ▸ small_of_equinum e
  · exact trans (small_of_equinum e) (sub_bound (M.omega_ord.1 _ t))
  · rcases o.2.2 _ hd t with p|p
    · rw [← p] at hd'
      exact (not_self M _ hd').elim
    · exact (not_self M _ (o.1.1.1 _ hd' _ p)).elim

/-- Shift the copy of ω and leave the rest fixed. -/
theorem add_one (h : M.sub M.omega a) : M.AtMost (M.succ a) a := by
  obtain ⟨r,hr⟩ := M.relate (M.succ a) a (push a (push M.omega (M.env M.empty)))
    (fun s => (s 0 = s 2 ∧ s 1 = s 4) ∨ (M.mem (s 0) (s 3) ∧ s 1 = M.succ (s 0)) ∨
      (¬M.mem (s 0) (s 3) ∧ s 1 = s 0)) (by sets16410)
  change M.Rel (M.succ a) a r (fun x y => (x = a ∧ y = M.empty) ∨
    (M.mem x M.omega ∧ y = M.succ x) ∨ (¬M.mem x M.omega ∧ y = x)) at hr
  apply disjoint_codes hr
  · intro x hx
    rcases (M.mem_succ _ _).mp hx with u|u
    · by_cases v : M.mem x M.omega
      · exact ⟨_,h _ (M.laws.infinity.1.2 _ v),.inr (.inl ⟨v,rfl⟩)⟩
      · exact ⟨x,u,.inr (.inr ⟨v,rfl⟩)⟩
    · exact ⟨_,h _ M.laws.infinity.1.1,.inl ⟨u,rfl⟩⟩
  · intro x z y _ _ _ p q
    rcases p with ⟨u,e⟩|⟨u,e⟩|⟨u,e⟩ <;> rcases q with ⟨v,t⟩|⟨v,t⟩|⟨v,t⟩
    · exact u.trans v.symm
    · exact (M.succ_ne _ (t.symm.trans e)).elim
    · exact (v ((e.symm.trans t) ▸ M.laws.infinity.1.1)).elim
    · exact (M.succ_ne _ (e.symm.trans t)).elim
    · exact M.succ_inj u v (e.symm.trans t)
    · exact (v ((e.symm.trans t) ▸ M.laws.infinity.1.2 _ u)).elim
    · exact (u ((t.symm.trans e) ▸ M.laws.infinity.1.1)).elim
    · exact (u ((t.symm.trans e) ▸ M.laws.infinity.1.2 _ v)).elim
    · exact e.symm.trans t

theorem larger (h : M.InfiniteCard b) (t : M.mem a b) :
    ∃ d, M.mem d b ∧ M.mem a d := by
  have low (e : M.mem a M.omega) : ∃ d, M.mem d b ∧ M.mem a d := by
    have hi := M.laws.infinity.1.2 _ e
    exact ⟨M.succ a,h.2.elim (fun p => p.symm ▸ hi) (fun p => h.1.1.1 _ p _ hi),
      (M.mem_succ _ _).mpr (.inr rfl)⟩
  rcases h.2 with e|e
  · exact low (e ▸ t)
  have hw : M.sub M.omega a ∨ M.mem a M.omega := by
    rcases h.1.1.2.2 _ _ t e with eq|p|p
    · exact .inl (eq.symm ▸ (show M.sub M.omega M.omega from fun _ v => v))
    · exact .inr p
    · exact .inl (h.1.1.2.1 _ t _ p)
  rcases hw with hu|hu
  · apply Classical.byContradiction
    intro n
    refine smaller h.1 t (trans (sub_bound (b := M.succ a) ?_) (add_one hu))
    intro x hx
    apply (M.mem_succ _ _).mpr
    rcases h.1.1.2.2 _ _ hx t with p|p|p
    · exact .inr p
    · exact .inl p
    · exact (n ⟨x,hx,p⟩).elim
  · exact low hu

end IU16410.ZFCModel
