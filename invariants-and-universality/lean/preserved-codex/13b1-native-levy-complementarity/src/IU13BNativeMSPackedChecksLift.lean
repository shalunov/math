import IU13BNativeMSPackedActiveLift

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B1.Large
variable {M E : ZFCModel.{0}}

private theorem old_graph_result (e : Inclusion M E) {F i : M.obj} {y : E.obj}
    (h : E.atPair (e.j F) (e.j i) y) :
    ∃ b, M.atPair F i b ∧ e.j b = y := by
  obtain ⟨a,b,p,ai,by'⟩ := Emb.Eval.old_edge e h
  exact ⟨b,(e.inj _ _ ai) ▸ p,by'⟩

theorem weak_packed_rank_checks_are_check (e : Inclusion M E) {π F O J C n l r g : M.obj}
    (fm : M.Map F M.omega C) (nw : M.mem n M.omega)
    (shape : ∀ s, M.mem s C → ∃ j m z a, WeakStageKey M s j m z a) :
    WeakPackedRanks E (e.j π) (e.j F) (e.j O) (e.j J) (e.j n) (e.j l) (e.j r) (e.j g)
      E.empty E.one E.two ↔
    WeakPackedRanks M π F O J n l r g M.empty M.one M.two := by
  have ar i (iw : M.mem i n) := weak_active_index_check (π := π) (l := l) (r := r)
    (n := n) e fm (M.omega_ord.1 _ nw _ iw) shape
  constructor
  · intro h
    refine ⟨fun i A b iw act io gb => ?_,fun i j f b c q iw jw ai aj qe qf bi cj => ?_⟩
    · exact (e.mem _ _).mp (h.1 _ _ _ ((e.mem _ _).mpr iw) ((ar _ iw).mpr act)
        ((e.graph _ _ _).mpr io) ((e.graph _ _ _).mpr gb))
    · have e' : e.j q = E.ordered (e.j i) (e.j j) := (congrArg e.j qe).trans (e.ordered _ _)
      obtain ⟨d,bd,cd⟩ := h.2 _ _ _ _ _ _ ((e.mem _ _).mpr iw) ((e.mem _ _).mpr jw)
        ((ar _ iw).mpr ai) ((ar _ jw).mpr aj) e' ((e.graph _ _ _).mpr qf)
          ((e.graph _ _ _).mpr bi) ((e.graph _ _ _).mpr cj)
      obtain ⟨d,dd,rfl⟩ := old_graph_result e bd
      exact ⟨d,dd,(e.mem _ _).mp cd⟩
  · intro h
    refine ⟨fun i A b iw act io gb => ?_,fun i j f b c q iw jw ai aj qe qf bi cj => ?_⟩
    · obtain ⟨i,iOld,rfl⟩ := (e.members _ _).mp iw
      obtain ⟨A,ioOld,rfl⟩ := old_graph_result e io
      obtain ⟨b,gbOld,rfl⟩ := old_graph_result e gb
      exact (e.mem _ _).mpr (h.1 _ _ _ iOld ((ar _ iOld).mp act) ioOld gbOld)
    · obtain ⟨i,iOld,rfl⟩ := (e.members _ _).mp iw
      obtain ⟨j,jOld,rfl⟩ := (e.members _ _).mp jw
      obtain ⟨b,biOld,rfl⟩ := old_graph_result e bi
      obtain ⟨c,cjOld,rfl⟩ := old_graph_result e cj
      rw [←e.ordered] at qe
      subst q
      obtain ⟨f,qfOld,rfl⟩ := old_graph_result e qf
      obtain ⟨d,fd,cd⟩ := h.2 _ _ _ _ _ _ iOld jOld ((ar _ iOld).mp ai) ((ar _ jOld).mp aj) rfl qfOld biOld cjOld
      exact ⟨_,(e.graph _ _ _).mpr fd,(e.mem _ _).mpr cd⟩

end IU13B1.NativeProjection
