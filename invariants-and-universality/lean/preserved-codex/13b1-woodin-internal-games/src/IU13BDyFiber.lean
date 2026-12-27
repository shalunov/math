import IU13BDyExpand

/-! A repeated value forces both internal tapes to be eventually constant. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}

def Eventually (M : ZFCModel.{u}) (o x : M.obj) :=
  ∃ n, M.mem n o ∧ ((∀ i, M.mem i o → M.mem n i → M.mem i x) ∨
    (∀ i, M.mem i o → M.mem n i → ¬ M.mem i x))

theorem diverge (hx : real M x) (hy : real M y) (ne : x ≠ y) :
    ∃ i, M.mem i M.omega ∧ same M i x y ∧
      ((M.mem i x ∧ ¬ M.mem i y) ∨ (¬ M.mem i x ∧ M.mem i y)) := by
  obtain ⟨D,p'⟩ := M.cut M.omega (push x (M.env y))
    (fun t => ¬ (M.mem (t 0) (t 1) ↔ M.mem (t 0) (t 2))) (by int16410)
  change ∀ i, M.mem i D ↔ M.mem i M.omega ∧ ¬(M.mem i x ↔ M.mem i y) at p'
  have n : D ≠ M.empty := fun e => ne (real_ext hx hy (fun i hi =>
    Classical.byContradiction fun q' => M.laws.empty_spec _ (e ▸ (p' _).mpr ⟨hi,q'⟩)))
  obtain ⟨i,m,z⟩ := M.laws.foundation D n
  obtain ⟨hi,k'⟩ := (p' _).mp m
  refine ⟨i,hi,fun j hj => Classical.byContradiction fun q' => z _ hj
    ((p' _).mpr ⟨M.omega_ord.1 _ hi _ hj,q'⟩),?_⟩
  by_cases a' : M.mem i x
  · exact .inl ⟨a',fun b' => k' ⟨fun _ => b',fun _ => a'⟩⟩
  · exact .inr ⟨a',Classical.byContradiction fun b' =>
      k' ⟨fun r' => (a' r').elim,fun r' => (b' r').elim⟩⟩

theorem endpoint (s : Setup L J F) (w : Path L J F x u) (h : Inside M L.order u p)
    (m : PairAt M u i a b) (d' : p = a ∨ p = b) : Eventually M M.omega x := by
  have l := s.valid
  refine ⟨i,(info s w m).1,?_⟩
  rcases d' with rfl|rfl
  · right
    intro j hj ij n
    obtain ⟨c,d,k'⟩ := exists_row w j hj
    have le := (nested_rows s w _ hj _ _ _ _ _ ij m k').1
    obtain ⟨_,t',_,⟨_,q'⟩|⟨z,_⟩⟩ := step s w k'
    · exact not_back l (weak_strict l le t'.1) (h _ _ _ q').1
    · exact z n
  · left
    intro j hj ij
    obtain ⟨c,d,k'⟩ := exists_row w j hj
    have le := (nested_rows s w _ hj _ _ _ _ _ ij m k').2
    obtain ⟨_,t',_,⟨n,_⟩|⟨_,q'⟩⟩ := step s w k'
    · exact n
    · exact (not_back l (strict_weak l t'.2.1 le) (h _ _ _ q').2).elim

theorem anti (l : L.Valid) (a' : L.le p q) (b' : L.le q p) : p = q :=
  a'.elim id fun m => (not_back l m b').elim

theorem fibers (e : Expansion L I J F f) (hx : real M x) (hy : real M y)
    (eq : M.app f x = M.app f y) :
    x = y ∨ (Eventually M M.omega x ∧ Eventually M M.omega y) := by
  by_cases ne : x = y
  · exact .inl ne
  right
  have s := e.setup
  obtain ⟨i,hi,d',g'⟩ := diverge hx hy ne
  obtain ⟨u,w,h⟩ := e.value _ hx
  obtain ⟨v,w',h'⟩ := e.value _ hy
  rw [←eq] at h'
  obtain ⟨a,b,m⟩ := exists_row w i hi
  have n := match_row s w w' _ hi d' _ _ m
  obtain ⟨c,_,a',p'⟩ := step s w m
  obtain ⟨d,_,b',q'⟩ := step s w' n
  obtain rfl := centers s a' b'
  rcases g' with ⟨u',v'⟩|⟨u',v'⟩
  · obtain ⟨_,p'⟩ := p'.resolve_right (fun z => z.1 u')
    obtain ⟨_,q'⟩ := q'.resolve_left (fun z => v' z.1)
    have l := anti s.valid (h' _ _ _ q').2 (h _ _ _ p').1
    exact ⟨endpoint s w h p' (.inl l),endpoint s w' h' q' (.inr l)⟩
  · obtain ⟨_,p'⟩ := p'.resolve_left (fun z => u' z.1)
    obtain ⟨_,q'⟩ := q'.resolve_right (fun z => z.1 v')
    have l := anti s.valid (h _ _ _ p').2 (h' _ _ _ q').1
    exact ⟨endpoint s w h p' (.inr l),endpoint s w' h' q' (.inl l)⟩

end IU13B.ModelBT.Line.Dyad
