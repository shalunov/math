import SharpActualEMCrossRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Express the row condition through the two assignment graphs so
that separation applies to the entire internal length predicate. -/
private def emCrossGraph (V : ZFCModel.{0}) (o C U W S T R B n : V.obj) : Prop :=
  ∀ a b, V.Map a o U → V.Map b o W →
    (∀ h x y, V.mem h o → V.atPair a h x → V.atPair b h y →
      V.atPair R x y ∨ V.mem h n ∧ V.atPair B x y) →
    ∀ c, V.mem c C → (V.atPair S c a ↔ V.atPair T c b)

private theorem emCrossRead {V : ZFCModel.{0}} {C U W S T R B n : V.obj} :
    emCrossGraph V V.omega C U W S T R B n ↔ sharpEMCrossAt V C U W S T R B n := by
  constructor
  · intro all a b am bm row
    refine all a b am bm ?_
    intro h x y hw hx hy
    rw [← map_at am hx,← map_at bm hy]
    exact row h hw
  · intro all a b am bm row
    exact all a b am bm (fun h hw => row h _ _ hw (am.2 _ hw).2 (bm.2 _ hw).2)

/-- Foundation on the internal set of failing lengths handles every
natural of the model, including externally nonstandard lengths. -/
theorem sharp_actual_em_cross_length {V : ZFCModel.{0}} {C U W S T R B : V.obj}
    (base : sharpEMCross V C U W S T R)
    (step : ∀ n, V.mem n V.omega → sharpEMCrossAt V C U W S T R B n →
      sharpEMCrossAt V C U W S T R B (V.succ n)) :
    ∀ n, V.mem n V.omega → sharpEMCrossAt V C U W S T R B n := by
  obtain ⟨D,cut⟩ := V.cut V.omega
    (push C (push U (push W (push S (push T (push R (push B (V.env V.omega))))))))
    (fun s => ¬ emCrossGraph V (s 8) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0))
    (by
      unfold emCrossGraph
      repeat first | apply D.graph | apply D.atom | apply D.atPair | apply D.both
                   | apply D.either | apply D.iff | apply D.neg | apply D.imp | apply D.every)
  have read (m) : V.mem m D ↔ V.mem m V.omega ∧ ¬ sharpEMCrossAt V C U W S T R B m :=
    (cut m).trans (and_congr Iff.rfl (not_congr emCrossRead))
  intro n nw
  apply Classical.byContradiction
  intro bad
  obtain ⟨m,md,least⟩ := V.laws.foundation D (nonempty_set ((read _).mpr ⟨nw,bad⟩))
  obtain ⟨mw,fail⟩ := (read m).mp md
  apply fail
  rcases V.pred m mw with rfl|⟨h,hw,rfl⟩
  · intro a b am bm row
    exact base a b am bm (fun h hw =>
      (row h hw).resolve_right (fun h0 => V.laws.empty_spec _ h0.1))
  · exact step h hw (Classical.byContradiction fun no =>
      least h ((V.mem_succ _ _).mpr (.inr rfl)) ((read h).mpr ⟨hw,no⟩))

/-- Dropping both heads shortens the exceptional prefix by one. -/
theorem sharp_actual_em_cross_tail {V : ZFCModel.{0}} {U W R B n a b x y : V.obj}
    (nw : V.mem n V.omega) (am : V.Map a V.omega U) (bm : V.Map b V.omega W)
    (xm : V.Map x V.omega U) (ym : V.Map y V.omega W)
    (pa : sharpAssignmentPush V x a (V.app a V.empty))
    (pb : sharpAssignmentPush V y b (V.app b V.empty))
    (row : sharpEMCrossRow V R B (V.succ n) a b) : sharpEMCrossRow V R B n x y := by
  intro h hw
  have shifted := row _ (V.laws.infinity.1.2 _ hw)
  rw [map_at am (pa.2 _ _ _ hw rfl (xm.2 _ hw).2),
      map_at bm (pb.2 _ _ _ hw rfl (ym.2 _ hw).2)] at shifted
  refine shifted.imp_right (fun e => ⟨?_,e.2⟩)
  have hs : V.mem h (V.succ h) := (V.mem_succ _ _).mpr (.inr rfl)
  exact ((V.mem_succ _ _).mp e.1).elim (fun sn => (ord_mem V.omega_ord nw).1 _ sn _ hs)
    (fun eq => eq ▸ hs)

end IU13B2.Dyadic.InternalTree.Loom
