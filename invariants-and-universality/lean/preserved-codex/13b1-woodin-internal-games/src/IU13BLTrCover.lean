import IU13BWExtension

/-! A transitive source containing the level graph suffices. The
embedding need not have a rank level as its domain. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel

theorem lower_image {M : ZFCModel.{0}} {X Z j θ H a : M.obj}
    (e : Elementary M X Z j) (tx : M.isTrans X) (tz : M.isTrans Z)
    (o : M.Ordinal θ) (h : levels M θ H) (mh : M.mem H X) (mt : M.mem θ X)
    (l : M.mem a θ) (sub : M.sub (M.app H a) Z) :
    M.sub (M.app H a) (M.app j (M.app H θ)) := by
  have high := e.ordinal_sub_image tx tz mt o
  have inside : M.sub (M.succ a) (M.app j θ) := by
    intro b m
    apply high
    exact ((M.mem_succ _ _).mp m).elim (o.1 _ l _) (fun w => w.symm ▸ l)
  have graph := Emb.transfer_levels e tx tz mt mh h o
  have jh := (e.1.2 _ mh).1
  have edge : M.atPair (M.app j H) a (M.app H a) :=
    (graph.agree tz jh o h l inside sub (at_top _ _)).mpr rfl
  have ma := tz _ (e.1.2 _ mt).1 _ (high _ l)
  have ml := Emb.edge_mem tz jh edge
  obtain ⟨_,m⟩ := h.1
  have top := Emb.edge_mem tx mh (m.2 _ (at_top _ _)).2
  have range : ∀ i, M.mem i X → M.mem i θ → ∀ V, M.mem V X →
      Emb.Link M X H i V → M.mem V (M.app H θ) := by
    intro i mi lt V mv p
    rw [← map_at m ((Emb.link_iff tx mh mi mv).mp p)]
    exact Emb.level_mem h (at_top _ _) lt
  have test := ((Emb.member M 4 0).imp (((Emb.dLink M).imp (Emb.member M 5 1)).all 5)).all 4
  have mem : M.mem (M.app H a) (M.app j (M.app H θ)) :=
    (e.transfer3 test mt top mh).mp range a ma (high _ l) _ ml
      ((Emb.link_iff tz jh ma ml).mpr edge)
  exact e.map_trans tz top (h.trans o (at_top _ _)) _ mem

end IU13B1.Large.Lift
