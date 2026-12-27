import IU13BLzIntervalsRestrict

/-! Radii are read from the ordinary natural-number map of the field.
All induction, including monotonic bounds, takes place inside M. -/
namespace IU13B.ModelBT.Line.Intervals
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}} {L : Line M} {N a c i x y u v : M.obj}

structure Naturals (M : ZFCModel.{u}) (L : Line M) (N : M.obj) : Prop where
  map : M.Map N M.omega L.X
  zero : M.app N M.empty = L.z
  succ : ∀ j, M.mem j M.omega → M.app N (M.succ j) = L.add (M.app N j) L.o
  unbounded : ∀ z, M.mem z L.X → ∃ j, M.mem j M.omega ∧ L.lt z (M.app N j)

theorem naturals (l : L.Valid) : ∃ N, Naturals M L N := by
  obtain ⟨m,p,q,r,w⟩ := l.archimedean
  exact ⟨m,p,q,r,w⟩

theorem nonnegative (l : L.Valid) (n : Naturals M L N) (hi : M.mem i M.omega) :
    L.le L.z (M.app N i) := by
  have w : ∀ j, M.mem j M.omega → ∀ y, M.atPair N j y → L.le L.z y := by
    refine M.induct (push N (push L.z (M.env L.order)))
      (fun a => ∀ y, M.atPair (a 1) (a 0) y → (a 2 = y ∨ M.atPair (a 3) (a 2) y))
      (by int16410) ?_ ?_
    · intro y h
      have e : M.app N M.empty = y := map_at n.map h
      exact .inl (n.zero.symm.trans e)
    · intro j hj ih y h
      have e : M.app N (M.succ j) = y := map_at n.map h
      rw [←e,n.succ _ hj]
      exact .inr (weak_strict l (ih _ (n.map.2 _ hj).2) (lt_add l (n.map.2 _ hj).1 l.pos))
  exact w i hi _ (n.map.2 _ hi).2

theorem symmetric (l : L.Valid) (ha : M.mem a L.X) (_hc : M.mem c L.X)
    (eq : L.add c a = L.z) (m : L.le L.z c) : L.le a c := by
  rcases m with m|m
  · rw [←m,zero_add l ha] at eq
    exact .inl (eq.trans m)
  · have y := add_shift l m ha
    rw [zero_add l ha,eq] at y
    exact .inr (chain_lt l y m)

theorem large (l : L.Valid) (hx : M.mem x L.X) (hy : M.mem y L.X) :
    ∃ z, M.mem z L.X ∧ L.le x z ∧ L.le y z := by
  rcases l.total _ _ hx hy with m|m|m
  · exact ⟨_,hy,.inl m,.inl rfl⟩
  · exact ⟨_,hy,.inr m,.inl rfl⟩
  · exact ⟨_,hx,.inl rfl,.inr m⟩

theorem reverse_neg (l : L.Valid) (ha : M.mem a L.X) (hu : M.mem u L.X)
    (hx : M.mem x L.X) (hc : M.mem c L.X) (h : L.add c a = L.z)
    (e : L.add x u = L.z) (d : L.lt u c) : L.lt a x := by
  have k := add_shift l d hx
  rw [l.add_comm _ _ hu hx,e] at k
  apply unshift l ha hx hc
  rw [l.add_comm _ _ ha hc,h,l.add_comm _ _ hx hc]
  exact k

theorem cover_two (l : L.Valid) (n : Naturals M L N)
    (hx : M.mem x L.X) (hy : M.mem y L.X) :
    ∃ i, M.mem i M.omega ∧ i ≠ M.empty ∧ ∀ a, M.mem a L.X →
      L.add (M.app N i) a = L.z →
        L.lt a x ∧ L.lt x (M.app N i) ∧ L.lt a y ∧ L.lt y (M.app N i) := by
  obtain ⟨u,hu,xu⟩ := l.neg _ hx
  obtain ⟨v,hv,yv⟩ := l.neg _ hy
  obtain ⟨r,hr,p,q⟩ := large l hx hy
  obtain ⟨s,hs,w,z⟩ := large l hu hv
  obtain ⟨t,ht,b,d⟩ := large l hr hs
  obtain ⟨k,hk,t'⟩ := n.unbounded _ ht
  have i := M.laws.infinity.1.2 _ hk
  have next : L.lt t (M.app N (M.succ k)) := by
    rw [n.succ _ hk]
    exact chain_lt l t' (lt_add l (n.map.2 _ hk).1 l.pos)
  have r' := weak_strict l b next
  have s' := weak_strict l d next
  exact ⟨_,i,M.succ_ne k,fun a ha eq =>
    ⟨reverse_neg l ha hu hx (n.map.2 _ i).1 eq xu (weak_strict l w s'),
    weak_strict l p r',reverse_neg l ha hv hy (n.map.2 _ i).1 eq yv
      (weak_strict l z s'),weak_strict l q r'⟩⟩

theorem positive_half (l : L.Valid) (n : Naturals M L N) (hi : M.mem i M.omega)
    (ne : i ≠ M.empty) (ha : M.mem a L.X) (eq : L.add (M.app N i) a = L.z) :
    L.lt a (M.app N i) := by
  obtain h|⟨j,hj,rfl⟩ := M.pred _ hi
  · exact (ne h).elim
  have m : L.lt L.z (M.app N (M.succ j)) := by
    rw [n.succ _ hj]
    exact weak_strict l (nonnegative l n hj) (lt_add l (n.map.2 _ hj).1 l.pos)
  have y' := add_shift l m ha
  rw [zero_add l ha,eq] at y'
  exact chain_lt l y' m

end IU13B.ModelBT.Line.Intervals
