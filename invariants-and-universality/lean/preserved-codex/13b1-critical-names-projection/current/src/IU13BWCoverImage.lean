import IU13BWRealize

/-! A covered level is contained in the image of the top level.
Transfer membership of each proper graph value in the top level,
including at indices outside the range of the embedding. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU13B1.Large
variable {M : ZFCModel.{0}} {δ θ V H l N j : M.obj}

theorem cover_image (v : levels M δ V) (o : M.Ordinal θ) (r : room M δ θ)
    (h : levels M θ H) (n : M.isTrans N) (e : Elementary M (M.app H θ) N j)
    (ld : M.mem l δ) (incl : M.sub (M.app V l) N) :
    M.sub (M.app V l) (M.app j (M.app V δ)) := by
  have d := r.first o
  have od := ord_mem o d
  have tx := h.trans o (at_top _ _)
  have md := h.ordinals o (at_top _ _) _ d
  have mv := r.graph_mem o h v
  obtain ⟨_,m⟩ := v.1
  have top := Emb.edge_mem tx mv (m.2 _ (at_top _ _)).2
  have lift := e.transfer3 (((Emb.member M 4 0).imp
    (((Emb.dLink M).imp (Emb.member M 5 1)).all 5)).all 4) md top mv
  have range : ∀ i, M.mem i N → M.mem i (M.app j δ) → ∀ W, M.mem W N →
      Emb.Link M N (M.app j V) i W → M.mem W (M.app j (M.app V δ)) := by
    apply lift.mp
    intro i mi id W mw link
    have p := (Emb.link_iff tx mv mi mw).mp link
    rw [← map_at m p]
    exact (v.2 _ (at_top _ _) _).mpr ⟨i,id,fun _ t => t⟩
  have jl := e.ordinal_sub_image tx n md od _ ld
  have ml := n _ (e.1.2 _ md).1 _ jl
  have jv := (e.1.2 _ mv).1
  have edge : M.atPair (M.app j V) l (M.app V l) := by
    rw [← h.agree v o (below_top d) (below_top ld)] at incl ⊢
    exact (e.image_levels_iff_le o d v h n mv ld incl (at_top _ _)).mpr rfl
  have mlv := Emb.edge_mem n jv edge
  have low := range _ ml jl _ mlv ((Emb.link_iff n jv ml mlv).mpr edge)
  exact e.map_trans n top (v.trans od (at_top _ _)) _ low

end IU13B1.SmallNames
