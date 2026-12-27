import IU13BEmbOrdinals
import IU13BEmbRelative

/-! Agreement with the actual hierarchy up to a covered rank.
The index and tested elements need not lie in the embedding's range.
The cut of failures is a set of the original model. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {θ δ V H N j F η w a A : M.obj}

theorem Emb.RelativeLevels.agree (r : Emb.RelativeLevels M N η F)
    (tn : M.isTrans N) (mf : M.mem F N)
    (o : M.Ordinal θ) (h : levels M θ H)
    (lt : M.mem w θ) (inside : M.sub (M.succ w) η)
    (incl : M.sub (M.app H w) N) (le : M.mem a (M.succ w)) :
    M.atPair F a A ↔ A = M.app H a := by
  have ow := ord_mem o lt
  have toθ (b) (l : M.mem b (M.succ w)) : M.mem b (M.succ θ) :=
    ((M.mem_succ _ _).mp l).elim (fun m => below_top (o.1 _ lt _ m))
      (fun e => e.symm ▸ below_top lt)
  have covered (b) (l : M.mem b (M.succ w)) : M.sub (M.app H b) N := by
    rcases (M.mem_succ _ _).mp l with p|p
    · exact fun _ m => incl _ (h.mono o (below_top lt) p _ m)
    · rwa [p]
  obtain ⟨_,m⟩ := h.1
  obtain ⟨D,d⟩ := M.cut (M.succ w) (push F (M.env H))
    (fun s => ∃ y z, M.atPair (s 1) (s 0) y ∧ M.atPair (s 2) (s 0) z ∧ y ≠ z) (by int16410)
  change ∀ b, M.mem b D ↔ M.mem b (M.succ w) ∧
    ∃ y z, M.atPair F b y ∧ M.atPair H b z ∧ y ≠ z at d
  have bad {b y} (l : M.mem b (M.succ w)) (p : M.atPair F b y)
      (ne : y ≠ M.app H b) : M.mem b D :=
    (d b).mpr ⟨l,y,_,p,(m.2 _ (toθ b l)).2,ne⟩
  have uniq (Y) (p : M.atPair F a Y) : Y = M.app H a := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨b,hb,least⟩ := M.laws.foundation D (nonempty_set (bad le p ne))
    obtain ⟨l,y,z,f,g,diff⟩ := (d b).mp hb
    rw [← map_at m g] at diff
    have ih (c) (cb : M.mem c b) (u) (q : M.atPair F c u) : u = M.app H c :=
      Classical.byContradiction fun no =>
        least _ cb (bad (below_top (below_le ow l cb)) q no)
    apply diff
    apply M.laws.ext
    intro x
    have eq (mx : M.mem x N) : M.mem x y ↔ M.mem x (M.app H b) := by
      rw [(r b (inside _ l)).2 y f x mx,h.2 _ (toθ b l) x]
      apply exists_congr
      intro c
      apply and_congr_right
      intro cb
      constructor
      · rintro ⟨u,q,s⟩
        rwa [← ih _ cb _ q]
      · intro s
        obtain ⟨u,q⟩ := (r c (inside _ (below_top (below_le ow l cb)))).1
        exact ⟨u,q,by rwa [ih _ cb _ q]⟩
    exact ⟨fun q => (eq (tn _ (Emb.edge_mem tn mf f) _ q)).mp q,
      fun q => (eq (covered _ l _ q)).mpr q⟩
  refine ⟨uniq _,fun eq => ?_⟩
  obtain ⟨Y,p⟩ := (r a (inside _ le)).1
  rwa [eq,← uniq Y p]

theorem Elementary.image_levels_iff_le (e : Elementary M (M.app H θ) N j)
    (o : M.Ordinal θ) (d : M.mem δ θ) (v : levels M δ V) (h : levels M θ H)
    (tn : M.isTrans N) (hv : M.mem V (M.app H θ)) (low : M.mem w δ)
    (incl : M.sub (M.app H w) N) (ha : M.mem a (M.succ w)) :
    M.atPair (M.app j V) a A ↔ A = M.app H a := by
  have tx := h.trans o (at_top _ _)
  have md := h.ordinals o (at_top _ _) _ d
  have od := ord_mem o d
  have t := Emb.transfer_levels e tx tn md hv v od
  have sub := e.ordinal_sub_image tx tn md od
  have inδ : M.sub (M.succ w) δ := fun b l =>
    ((M.mem_succ _ _).mp l).elim (od.1 _ low _) (fun p => p.symm ▸ low)
  exact t.agree tn (e.1.2 _ hv).1 o h (o.1 _ d _ low)
    (fun _ l => sub _ (inδ _ l)) incl ha

theorem Elementary.image_levels_iff (e : Elementary M (M.app H θ) N j)
    (o : M.Ordinal θ) (d : M.mem δ θ) (v : levels M δ V) (h : levels M θ H)
    (tn : M.isTrans N) (hv : M.mem V (M.app H θ)) (low : M.mem w δ)
    (incl : M.sub (M.app H w) N) (ha : M.mem a w) :
    M.atPair (M.app j V) a A ↔ A = M.app H a :=
  e.image_levels_iff_le o d v h tn hv low incl (below_top ha)

theorem Elementary.image_levels_at (e : Elementary M (M.app H θ) N j)
    (o : M.Ordinal θ) (d : M.mem δ θ) (v : levels M δ V) (h : levels M θ H)
    (tn : M.isTrans N) (hv : M.mem V (M.app H θ)) (low : M.mem w δ)
    (incl : M.sub (M.app H w) N) (ha : M.mem a w) :
    M.atPair (M.app j V) a (M.app H a) :=
  (e.image_levels_iff o d v h tn hv low incl ha).mpr rfl

theorem Elementary.image_levels_app (e : Elementary M (M.app H θ) N j)
    (o : M.Ordinal θ) (d : M.mem δ θ) (v : levels M δ V) (h : levels M θ H)
    (tn : M.isTrans N) (hv : M.mem V (M.app H θ)) (low : M.mem w δ)
    (incl : M.sub (M.app H w) N) (ha : M.mem a (M.succ w)) :
    M.app (M.app j V) a = M.app H a :=
  M.laws.application _ _ _ ((e.image_levels_iff_le o d v h tn hv low incl ha).mpr rfl)
    (fun _ => (e.image_levels_iff_le o d v h tn hv low incl ha).mp)

end IU13B1.Large
