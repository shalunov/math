import IU13BWLevels

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {θ δ H V a b c : M.obj}

theorem levels.agree (v : levels M θ H) (w : levels M δ V)
    (o : M.Ordinal θ) (le : M.mem δ (M.succ θ))
    (l : M.mem a (M.succ δ)) : M.app H a = M.app V a := by
  have incl (x) (h : M.mem x (M.succ δ)) : M.mem x (M.succ θ) :=
    ((M.mem_succ _ _).mp h).elim (fun e => below_top (below_le o le e)) (fun e => e.symm ▸ le)
  obtain ⟨D,t⟩ := M.cut (M.succ δ) (push H (M.env V))
    (fun s => ∃ y z, M.atPair (s 1) (s 0) y ∧ M.atPair (s 2) (s 0) z ∧ y ≠ z) (by int16410)
  change ∀ x, M.mem x D ↔ M.mem x (M.succ δ) ∧
    ∃ y z, M.atPair H x y ∧ M.atPair V x z ∧ y ≠ z at t
  obtain ⟨_,m⟩ := v.1
  obtain ⟨_,n⟩ := w.1
  have mk (x) (p : M.mem x (M.succ δ)) (bad : M.app H x ≠ M.app V x) : M.mem x D :=
    (t x).mpr ⟨p,_,_,(m.2 x (incl x p)).2,(n.2 x p).2,bad⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨b,hb,f⟩ := M.laws.foundation D (nonempty_set (mk _ l bad))
  obtain ⟨r,y,z,e,g,ne⟩ := (t b).mp hb
  rw [← map_at m e,← map_at n g] at ne
  apply ne
  apply M.laws.ext
  intro u
  rw [v.2 _ (incl _ r),w.2 _ r]
  apply exists_congr
  intro c
  apply and_congr_right
  intro h
  have le' := below_top (below_le (ordinal_le o le) r h)
  have eq : M.app H c = M.app V c := Classical.byContradiction fun a => f _ h (mk c le' a)
  rw [eq]

theorem levels.lift_subset (v : levels M θ H) (w : levels M δ V)
    (o : M.Ordinal θ) (lt : M.mem δ θ) (s : M.sub a (M.app V δ)) :
    M.mem a (M.app H θ) := by
  refine (v.2 _ (at_top _ _) _).mpr ⟨δ,lt,?_⟩
  rw [v.agree w o (below_top lt) (at_top _ _)]
  exact s

theorem levels.restrict (v : levels M θ H) (o : M.Ordinal θ)
    (lt : M.mem δ θ) : ∃ V, levels M δ V := by
  obtain ⟨W,m⟩ := v.1
  obtain ⟨V,t⟩ := M.relate (M.succ δ) W (M.env H)
    (fun s => M.atPair (s 2) (s 0) (s 1)) (by int16410)
  change M.Rel (M.succ δ) W V (fun x y => M.atPair H x y) at t
  have incl (x) (h : M.mem x (M.succ δ)) : M.mem x (M.succ θ) :=
    ((M.mem_succ _ _).mp h).elim (fun e => below_top (o.1 _ lt _ e)) (fun e => e.symm ▸ below_top lt)
  obtain ⟨f,r,u⟩ := select t (fun a h => ⟨_,m.2 a (incl a h)⟩)
  refine ⟨f,⟨W,r⟩,?_⟩
  intro a h x
  rw [← map_at m (u a h),v.2 _ (incl a h)]
  apply exists_congr
  intro b
  apply and_congr_right
  intro e
  rw [← map_at m (u b (below_top (below_le (ord_mem o lt) h e)))]

end IU13B1.Large
