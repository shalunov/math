import IU13BLLiftWorld
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {n X Y U V F H J A B D E R S i j s t a u v : M.obj}

/-- Restrict to an arbitrary stipulated extension rank. Containment of
the *graph* is what lets us locate the lower level on the target side. -/
theorem lift_rank {θ K δ κ l k : M.obj}
    (tx : M.isTrans X) (ty : M.isTrans Y) (h : TruthAlgebra M X Y J)
    (o : M.Ordinal θ) (w : levels M θ H) (v : levels M δ K)
    (p : M.mem (M.pair H θ) X) (lt : M.mem δ θ)
    (kd : M.mem κ δ) (ld : M.mem l δ)
    (sub : M.sub (M.app K l) Y) (b : M.sub A (M.app K δ))
    (eq : ∀ x, M.mem x X → M.app J x = M.app k x)
    (fix : ∀ i, M.mem i κ → M.app k i = i) (move : M.mem l (M.app k κ))
    (read : ∀ x, M.mem x (M.app K l) → (M.mem x A ↔ M.mem x (M.app k A))) :
    ∃ N j, M.isTrans N ∧ Elementary M (M.app H θ) N j ∧
      M.mem A (M.app H θ) ∧ M.mem κ (M.app H θ) ∧
      (∀ i, M.mem i κ → M.app j i = i) ∧ M.mem l (M.app j κ) ∧
      M.sub (M.app H l) N ∧
      ∀ x, M.mem x (M.app H l) → (M.mem x A ↔ M.mem x (M.app j A)) := by
  have mh := tx _ p H ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  have mt := tx _ p θ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨_,m⟩ := w.1
  have top := Emb.edge_mem tx mh (m.2 _ (at_top _ _)).2
  obtain ⟨j,e,q⟩ := h.restrict tx ty top
  have ta := w.trans o (at_top _ _)
  have mk := w.ordinals o (at_top _ _) _ (o.1 _ lt _ kd)
  have ma := w.lift_subset v o lt b
  have tie (x) (hx : M.mem x (M.app H θ)) := (q _ hx).trans (eq _ (tx _ top _ hx))
  have al := w.agree v o (below_top lt) (below_top ld)
  refine ⟨_,j,h.elementary.map_trans ty top ta,e,ma,mk,?_,?_,?_,?_⟩
  · exact fun _ hi => (tie _ (ta _ mk _ hi)).trans (fix _ hi)
  · rwa [tie _ mk]
  · exact lower_image h.elementary tx ty o w mh mt (o.1 _ lt _ ld) (al.symm ▸ sub)
  · rw [al,tie _ ma]
    exact read

end IU13B1.Large.Lift
