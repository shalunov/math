import IU13B1Preservation

/-! The ordinal parameter need not be well-founded outside M. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {θ δ H V a b c : M.obj}

theorem below_top (h : M.mem a θ) : M.mem a (M.succ θ) :=
  (M.mem_succ _ _).mpr (.inl h)

theorem at_top (M : ZFCModel.{u}) (a : M.obj) : M.mem a (M.succ a) :=
  (M.mem_succ _ _).mpr (.inr rfl)

theorem below_le (o : M.Ordinal θ) (l : M.mem a (M.succ θ)) (p : M.mem b a) :
    M.mem b θ :=
  ((M.mem_succ _ _).mp l).elim (fun h => o.1 _ h _ p) fun h => h ▸ p

theorem ordinal_le (o : M.Ordinal θ) (l : M.mem a (M.succ θ)) : M.Ordinal a :=
  ((M.mem_succ _ _).mp l).elim (ord_mem o) fun h => h.symm ▸ o

theorem levels.mono (v : levels M θ H) (o : M.Ordinal θ)
    (bθ : M.mem b (M.succ θ)) (ab : M.mem a b) : M.sub (M.app H a) (M.app H b) := by
  intro x hx
  obtain ⟨c,hc,q⟩ := (v.2 _ (below_top (below_le o bθ ab)) _).mp hx
  exact (v.2 _ bθ _).mpr ⟨c,(ordinal_le o bθ).1 _ ab _ hc,q⟩

theorem levels.trans (v : levels M θ H) (o : M.Ordinal θ)
    (l : M.mem a (M.succ θ)) : M.isTrans (M.app H a) := by
  intro x h y p
  obtain ⟨b,hb,q⟩ := (v.2 _ l _).mp h
  exact v.mono o l hb y (q y p)

theorem levels.sub_top (v : levels M θ H) (o : M.Ordinal θ)
    (l : M.mem a (M.succ θ)) : M.sub (M.app H a) (M.app H θ) := by
  rcases (M.mem_succ _ _).mp l with lt|eq
  · exact v.mono o (at_top _ _) lt
  · subst a
    exact fun _ p => p

theorem levels.ordinals (v : levels M θ H) (o : M.Ordinal θ)
    (l : M.mem a (M.succ θ)) : M.sub a (M.app H a) := by
  obtain ⟨D,t⟩ := M.cut (M.succ θ) (M.env H)
    (fun s => ∃ y, M.atPair (s 1) (s 0) y ∧ ¬ M.sub (s 0) y) (by int16410)
  change ∀ x, M.mem x D ↔ M.mem x (M.succ θ) ∧
    ∃ y, M.atPair H x y ∧ ¬M.sub x y at t
  obtain ⟨_,m⟩ := v.1
  apply Classical.byContradiction
  intro bad
  obtain ⟨b,hb,w⟩ := M.laws.foundation D (nonempty_set
    ((t a).mpr ⟨l,_,(m.2 _ l).2,bad⟩))
  obtain ⟨r,y,e,ny⟩ := (t b).mp hb
  rw [← map_at m e] at ny
  apply ny
  intro c hc
  apply (v.2 _ r _).mpr
  refine ⟨c,hc,?_⟩
  have le := below_top (below_le o r hc)
  exact Classical.byContradiction fun n => w c hc ((t _).mpr ⟨le,_,(m.2 _ le).2,n⟩)

end IU13B1.Large
