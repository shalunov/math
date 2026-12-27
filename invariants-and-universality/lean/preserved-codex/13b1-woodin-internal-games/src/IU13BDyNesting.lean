import IU13BDyRead

namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}

theorem nested_rows (s : Setup L J F) (w : Path L J F x u) :
    ∀ j, M.mem j M.omega → ∀ i a b c d, M.mem i j →
      PairAt M u i a b → PairAt M u j c d → L.le a c ∧ L.le d b := by
  refine M.induct (push u (M.env L.order))
    (fun t => ∀ i a b c d, M.mem i (t 0) → PairAt M (t 1) i a b →
      PairAt M (t 1) (t 0) c d →
      (a = c ∨ M.atPair (t 2) a c) ∧ (d = b ∨ M.atPair (t 2) d b))
    (by repeat first | apply def_pairAt | apply D.equal | apply D.atPair | apply D.both |
          apply D.either | apply D.atom | apply D.every | apply D.imp) ?_ ?_
  · exact fun i _ _ _ _ hi => (M.laws.empty_spec i hi).elim
  intro j hj ih i a b c d ij h k
  obtain ⟨p,q,g'⟩ := exists_row w _ hj
  have e : L.le a p ∧ L.le q b := by
    rcases (M.mem_succ _ _).mp ij with e|rfl
    · exact ih _ _ _ _ _ e h g'
    · obtain ⟨rfl,rfl⟩ := unique w h g'
      exact ⟨.inl rfl,.inl rfl⟩
  obtain ⟨l,v,_,⟨_,m⟩|⟨_,m⟩⟩ := step s w g'
  · obtain ⟨rfl,rfl⟩ := unique w k m
    exact ⟨.inr (weak_strict s.valid e.1 v.1),e.2⟩
  · obtain ⟨rfl,rfl⟩ := unique w k m
    exact ⟨e.1,.inr (strict_weak s.valid v.2.1 e.2)⟩

theorem shrink_rows (s : Setup L J F) (w : Path L J F x u)
    (p : PairAt M u i a b) (q : PairAt M u j c d) (h : M.sub i j) :
    L.le a c ∧ L.le d b := by
  have n := (info s w q).1
  rcases M.omega_ord.2.2 _ _ (info s w p).1 n with rfl|k|k
  · obtain ⟨rfl,rfl⟩ := unique w p q
    exact ⟨.inl rfl,.inl rfl⟩
  · exact nested_rows s w _ n _ _ _ _ _ k p q
  · exact (not_self M _ (h _ k)).elim

theorem cross (s : Setup L J F) (w : Path L J F x u)
    (p : PairAt M u i a b) (q : PairAt M u j c d) : L.lt a d := by
  obtain ⟨m,t'⟩ := info s w p
  obtain ⟨n,u'⟩ := info s w q
  rcases M.omega_ord.2.2 _ _ m n with rfl|k|k
  · obtain ⟨rfl,rfl⟩ := unique w p q
    exact t'
  · exact weak_strict s.valid (nested_rows s w _ n _ _ _ _ _ k p q).1 u'
  · exact strict_weak s.valid t' (nested_rows s w _ m _ _ _ _ _ k q p).2

theorem together (s : Setup L J F) (w : Path L J F x u)
    (p : PairAt M u i a b) (q : PairAt M u j c d) :
    ∃ k y z, PairAt M u k y z ∧ L.le a y ∧ L.le z d := by
  obtain ⟨k,n,h,h'⟩ := two_lengths (info s w p).1 (info s w q).1
  obtain ⟨y,z,r'⟩ := exists_row w _ n
  exact ⟨k,y,z,r',(shrink_rows s w p r' h).1,(shrink_rows s w q r' h').2⟩

theorem match_row (s : Setup L J F) (w : Path L J F x u) (w' : Path L J F y v) :
    ∀ i, M.mem i M.omega → same M i x y → ∀ a b, PairAt M u i a b → PairAt M v i a b := by
  refine M.induct (push u (push v (push x (M.env y))))
    (fun t => same M (t 0) (t 3) (t 4) → ∀ a b,
      PairAt M (t 1) (t 0) a b → PairAt M (t 2) (t 0) a b)
    (by unfold same
        repeat first | apply def_pairAt | apply D.iff | apply D.atom | apply D.every | apply D.imp) ?_ ?_
  · intro _ a b k
    obtain ⟨rfl,rfl⟩ := unique w k w.2.1
    exact w'.2.1
  intro i hi ih h a b k
  obtain ⟨p,q,m⟩ := exists_row w _ hi
  have m' : PairAt M v i p q := ih (fun j hj => h j ((M.mem_succ _ _).mpr (.inl hj))) _ _ m
  have t' : M.mem i x ↔ M.mem i y := h i ((M.mem_succ _ _).mpr (.inr rfl))
  obtain ⟨c,_,r',n⟩ := step s w m
  obtain ⟨d,_,u',n'⟩ := step s w' m'
  obtain rfl := centers s r' u'
  rw [← t'] at n'
  rcases n with ⟨z,k'⟩|⟨z,k'⟩ <;> obtain ⟨rfl,rfl⟩ := unique w k k' <;>
    rcases n' with ⟨z',k''⟩|⟨z',k''⟩
  · exact k''
  · exact (z' z).elim
  · exact (z z').elim
  · exact k''

end IU13B.ModelBT.Line.Dyad
