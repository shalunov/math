import RelayWoodinTypeBankNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

private theorem level_pair_succ {V : ZFCModel.{0}} {δ H α x y : V.obj}
    (h : levels V δ H) (next : V.mem (V.succ α) (V.succ δ))
    (hx : V.mem x (V.app H α)) (hy : V.mem y (V.app H α)) :
    V.mem (V.pair x y) (V.app H (V.succ α)) :=
  (h.2 _ next _).mpr ⟨α,at_top _ _,fun z hz =>
    ((V.laws.pair_spec x y z).mp hz).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)⟩

/-- The real Kuratowski pairing of two entries below a limit rank
remains below that same rank, without a common external rank bound. -/
theorem rank_limit_closed_ordered {V : ZFCModel.{0}} {δ H x y : V.obj}
    (h : levels V δ H) (o : V.Ordinal δ)
    (lim : ∀ α, V.mem α δ → V.mem (V.succ α) δ)
    (xδ : V.mem x (V.app H δ)) (yδ : V.mem y (V.app H δ)) :
    V.mem (V.ordered x y) (V.app H δ) := by
  obtain ⟨a,ad,xa⟩ := (h.2 _ (at_top _ _) _).mp xδ
  obtain ⟨b,bd,yb⟩ := (h.2 _ (at_top _ _) _).mp yδ
  obtain ⟨c,cd,ac,bc⟩ : ∃ c, V.mem c δ ∧ (a = c ∨ V.mem a c) ∧ (b = c ∨ V.mem b c) := by
    rcases o.2.2 _ _ ad bd with eq|lt|lt
    · subst b
      exact ⟨a,ad,.inl rfl,.inl rfl⟩
    · exact ⟨b,bd,.inr lt,.inl rfl⟩
    · exact ⟨a,ad,.inl rfl,.inr lt⟩
  have d₁ := lim _ cd
  have d₂ := lim _ d₁
  have d₃ := lim _ d₂
  have inc_a : V.sub (V.app H a) (V.app H c) := by
    rcases ac with eq|lt
    · subst a
      exact fun _ p => p
    · exact h.mono o (below_top cd) lt
  have inc_b : V.sub (V.app H b) (V.app H c) := by
    rcases bc with eq|lt
    · subst b
      exact fun _ p => p
    · exact h.mono o (below_top cd) lt
  have xc := (h.2 _ (below_top d₁) _).mpr ⟨c,at_top _ _,fun z hz => inc_a _ (xa z hz)⟩
  have yc := (h.2 _ (below_top d₁) _).mpr ⟨c,at_top _ _,fun z hz => inc_b _ (yb z hz)⟩
  have xx := level_pair_succ h (below_top d₂) xc xc
  have xy := level_pair_succ h (below_top d₂) xc yc
  exact h.sub_top o (below_top d₃) _ (level_pair_succ h (below_top d₃) xx xy)

theorem product_sub_limit_rank {V : ZFCModel.{0}} {δ H A B P : V.obj}
    (h : levels V δ H) (o : V.Ordinal δ)
    (lim : ∀ α, V.mem α δ → V.mem (V.succ α) δ)
    (a : V.sub A (V.app H δ)) (b : V.sub B (V.app H δ)) (p : V.Product A B P) :
    V.sub P (V.app H δ) := by
  intro z hz
  obtain ⟨x,y,hx,hy,rfl⟩ := (p _).mp hz
  exact rank_limit_closed_ordered h o lim (a _ hx) (b _ hy)

end IU13B2.Dyadic.InternalTree.Loom
