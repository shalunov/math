import RelayGStarTypedNative
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel

namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- Internal pointwise append: the entire old history, including
nonstandard indices, is preserved. The last value is the literal move. -/
theorem gstar_append {n X s x : V.obj}
    (m : V.Map s n X) (hx : V.mem x X) :
    ∃ t, V.Map t (V.succ n) X ∧ V.app t n = x ∧
      ∀ i, V.mem i n → V.app t i = V.app s i := by
  have nn : ¬V.mem n n := fun h => not_self V n h
  obtain ⟨R,r⟩ := V.relate (V.succ n) X (push n (push s (V.env x)))
    (fun q => (V.mem (q 0) (q 2) ∧ V.atPair (q 3) (q 0) (q 1)) ∨
      (q 0 = q 2 ∧ q 1 = q 4)) (by sets16410)
  change V.Rel (V.succ n) X R
    (fun i y => (V.mem i n ∧ V.atPair s i y) ∨ (i = n ∧ y = x)) at r
  obtain ⟨rm,rv⟩ := r.map (by
    intro i hi
    rcases (V.mem_succ _ _).mp hi with h | rfl
    · have mn := m.2 _ h
      refine ⟨_,mn.1,.inl ⟨h,mn.2⟩,?_⟩
      intro y _ e
      rcases e with ⟨_,e⟩|⟨e,_⟩
      · exact (map_at m e).symm
      · exact (nn (e ▸ h)).elim
    · refine ⟨x,hx,.inr ⟨rfl,rfl⟩,?_⟩
      intro y _ e
      exact e.elim (fun h => (nn h.1).elim) And.right)
  refine ⟨R,rm,?_ ,?_⟩
  · rcases rv _ ((V.mem_succ _ _).mpr (.inr rfl)) with e|e
    · exact (nn e.1).elim
    · exact e.2
  · intro i hi
    rcases rv _ ((V.mem_succ _ _).mpr (.inl hi)) with e|e
    · exact (map_at m e.2).symm
    · exact (nn (e.1 ▸ hi)).elim

end IU13B2.Dyadic.InternalTree.Loom
