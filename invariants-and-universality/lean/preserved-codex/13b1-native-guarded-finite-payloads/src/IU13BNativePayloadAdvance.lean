import IU13BNativePayloadFuse

namespace IU13B1.RankClock
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {b Y i j : M.obj}

/-- Adjacent preservation at all internal naturals implies preservation
    between arbitrary internal stages, including nonstandard lengths. -/
theorem native_all_prefixes (bm : M.Map b M.omega Y)
    (adj : ∀ n, M.mem n M.omega → M.sub (M.app b n) (M.app b (M.succ n)))
    (hj : M.mem j M.omega) (ij : M.mem i j) :
    M.sub (M.app b i) (M.app b j) := by
  intro y hy
  apply Classical.byContradiction
  intro bad
  obtain ⟨B,hB⟩ := M.cut M.omega (push i (push b (M.env y)))
    (fun r => M.mem (r 1) (r 0) ∧
      ∃ s, M.atPair (r 2) (r 0) s ∧ ¬ M.mem (r 3) s) (by int16410)
  change ∀ n, M.mem n B ↔ M.mem n M.omega ∧ M.mem i n ∧
    ∃ s, M.atPair b n s ∧ ¬ M.mem y s at hB
  have jB := (hB _).mpr ⟨hj,ij,_,(bm.2 _ hj).2,bad⟩
  obtain ⟨n,hn,minimal⟩ := M.laws.foundation B (nonempty_set jB)
  obtain ⟨nw,in',s,bs,ny⟩ := (hB _).mp hn
  rcases M.pred _ nw with eq|⟨m,mw,eq⟩
  · exact (M.laws.empty_spec _ (eq ▸ in')).elim
  subst n
  have sy : ¬M.mem y (M.app b (M.succ m)) := (map_at bm bs).symm ▸ ny
  have my : ¬M.mem y (M.app b m) := fun q => sy (adj _ mw _ q)
  rcases (M.mem_succ _ _).mp in' with im|ie
  · exact minimal _ ((M.mem_succ _ _).mpr (.inr rfl))
      ((hB _).mpr ⟨mw,im,_,(bm.2 _ mw).2,my⟩)
  exact my (ie ▸ hy)


/-- The checked branch transitions alone produce global coherence,
    and cofinal coverage of the internal domains then recovers exactly
    one model-coded function, with every historical decision retained. -/
theorem native_coherent_columns_fuse {I X len : M.obj}
    (bm : M.Map b M.omega Y)
    (adj : ∀ n, M.mem n M.omega → M.sub (M.app b n) (M.app b (M.succ n)))
    (typed : ∀ n, M.mem n M.omega → M.Map (M.app b n) (M.app len n) X)
    (covers : ∀ i, M.mem i I → ∃ n, M.mem n M.omega ∧ M.mem i (M.app len n)) :
    ∃ f, M.Map f I X ∧ ∀ n s i y, M.mem n M.omega → M.atPair b n s →
      M.mem i I → M.atPair s i y → M.atPair f i y := by
  apply native_fuse_payload_graph
  · intro i hi
    obtain ⟨n,hn,ni⟩ := covers i hi
    obtain ⟨hy,p⟩ := (typed _ hn).2 _ ni
    exact ⟨n,_,_,hn,(bm.2 _ hn).2,p,hy⟩
  · intro n m s t i x y hn hm bs bt _ sx ty
    rw [←map_at bm bs] at sx
    rw [←map_at bm bt] at ty
    rcases M.omega_ord.2.2 _ _ hn hm with e|h|h
    · subst m
      exact (map_at (typed _ hn) sx).symm.trans (map_at (typed _ hn) ty)
    · have s' := native_all_prefixes bm adj hm h _ sx
      exact (map_at (typed _ hm) s').symm.trans (map_at (typed _ hm) ty)
    · have t' := native_all_prefixes bm adj hn h _ ty
      exact (map_at (typed _ hn) sx).symm.trans (map_at (typed _ hn) t')

end IU13B1.RankClock
