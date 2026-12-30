import IU13BNativeRule5FrozenSlice
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

/-- Apply directly to the particular compiler dictionary. The original
stock need not bound unrelated name values by this moving rank. -/
theorem frozen_compiler_rows
    {U H P Raw Names Codes Nm EL ER ML MR Mk Par Var Global Fl Fr Bdy S F k : V.obj}
    (sy : Frame.Syntax V P Raw) (ident : Frame.Identity V k) (free : RawFree V Raw Var F)
    (tr : V.isTrans U) (ru : V.sub Raw U) (prod : V.Product Raw Names Codes)
    (nm : V.mem Nm Names)
    (valid : ∀ j x, V.atPair Nm j x ∨ V.atPair Global j x → V.mem x H)
    (rd : RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy)
    (ev : FrozenGlobal V H Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S) :
    Frame.Rows V P Raw k H S F Nm Var Global := by
  have eq (m) (h : V.mem m (V.singleton Nm)) : m = Nm :=
    ((V.laws.pair_spec _ _ _).mp h).elim id id
  have sub : V.sub (V.singleton Nm) Names := fun _ h => (eq _ h).symm ▸ nm
  have direct := ev.on_substock sy tr ru prod sub (by
    intro m ms
    rw [eq m ms]
    exact valid) rd
  exact rows_of_direct sy ident tr ru direct
    ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) free valid

theorem frozen_upper_rows
    {θ Tower β δ W K P Raw Names Codes Nm EL ER ML MR Mk Par Var Global Fl Fr Bdy S₁ F k namedδ : V.obj}
    (d : Inaccessible V δ) (lev : levels V δ W)
    (o : V.Ordinal θ) (w : levels V θ Tower)
    (bt : V.mem (V.succ β) (V.succ θ)) (db : V.mem δ β) (kd : V.mem K δ)
    (sy : Frame.Syntax V P Raw) (ident : Frame.Identity V k) (free : RawFree V Raw Var F)
    (prod : V.Product Raw Names Codes) (nm : V.mem Nm Names)
    (scope : ∀ j x, V.atPair Nm j x → V.mem x (V.app W K) ∨ x = K)
    (gl : ∀ j y, V.atPair Global j y ↔ j = namedδ ∧ y = δ)
    (rd : RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy)
    (up : FrozenGlobal V (V.app Tower (V.succ β)) Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S₁) :
    Frame.Rows V P Raw k (V.app Tower (V.succ β)) S₁ F Nm Var Global := by
  have inc : V.sub (V.app W δ) (V.app Tower (V.succ β)) := by
    rw [← w.agree lev o (below_top (below_le o bt (below_top db))) (at_top _ _)]
    exact w.mono o bt (below_top db)
  have tr := w.trans o bt
  refine frozen_compiler_rows sy ident free tr (tr _ (inc _ (parse_raw_rank d lev sy)))
    prod nm ?_ rd up
  intro j x edge
  rcases edge with p|p
  · apply inc
    exact (scope j x p).elim (lev.mono d.1.1 (at_top _ _) kd x)
      (fun eq => eq.symm ▸ lev.ordinals d.1.1 (at_top _ _) _ kd)
  · exact ((gl _ _).mp p).2.symm ▸ w.ordinals o bt _ (below_top db)

end IU13B1.RankClock.Rule5.Scope
