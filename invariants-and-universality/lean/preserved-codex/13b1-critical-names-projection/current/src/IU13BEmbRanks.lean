import IU13BEmbCover
import IU13BWCoherence

/-! A set of ordered pairs of elements of a common level lies only
finitely many levels higher. In particular the actual graph of the
hierarchy below an ordinal less than κ is in the domain of the embedding. -/
namespace IU13B1.Large.Emb
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {θ H k X Y j a b c d x y R F : M.obj}

theorem level_mem (v : levels M θ H) (l : M.mem b (M.succ θ)) (t : M.mem a b) :
    M.mem (M.app H a) (M.app H b) :=
  (v.2 _ l _).mpr ⟨_,t,fun _ h => h⟩

theorem pair_at (v : levels M θ H) (l : M.mem b (M.succ θ)) (t : M.mem a b)
    (hx : M.mem x (M.app H a)) (hy : M.mem y (M.app H a)) :
    M.mem (M.pair x y) (M.app H b) := by
  refine (v.2 _ l _).mpr ⟨a,t,fun z m => ?_⟩
  rcases (M.laws.pair_spec _ _ _).mp m with rfl|rfl
  · exact hx
  · exact hy

theorem ordered_at (v : levels M θ H) (lb : M.mem b (M.succ θ))
    (lc : M.mem c (M.succ θ)) (ab : M.mem a b) (bc : M.mem b c)
    (hx : M.mem x (M.app H a)) (hy : M.mem y (M.app H a)) :
    M.mem (M.ordered x y) (M.app H c) :=
  pair_at v lc bc (pair_at v lb ab hx hx) (pair_at v lb ab hx hy)

theorem small_product_subset (v : levels M θ H) (o : M.Ordinal θ)
    (ik : M.InfiniteCard k) (l : M.mem k (M.succ θ)) (p : M.mem a k)
    (s : ∀ t, M.mem t R → ∃ x y, M.mem x (M.app H a) ∧ M.mem y (M.app H a) ∧
      t = M.ordered x y) :
    M.mem R (M.app H k) := by
  obtain ⟨b,hb,ab⟩ := larger ik p
  obtain ⟨c,hc,bc⟩ := larger ik hb
  refine (v.2 _ l R).mpr ⟨c,hc,fun t ht => ?_⟩
  obtain ⟨x,y,hx,hy,rfl⟩ := s t ht
  exact ordered_at v (below_top (below_le o l hb)) (below_top (below_le o l hc)) ab bc hx hy

theorem small_relation (v : levels M θ H) (o : M.Ordinal θ)
    (ik : M.InfiniteCard k) (l : M.mem k (M.succ θ)) (p : M.mem a k)
    (s : ∀ t, M.mem t R → ∃ x y, M.mem x a ∧ M.mem y a ∧ t = M.ordered x y) :
    M.mem R (M.app H k) := by
  have sub := v.ordinals o (below_top (below_le o l p))
  apply small_product_subset v o ik l p
  intro t ht
  obtain ⟨x,y,hx,hy,rfl⟩ := s t ht
  exact ⟨_,_,sub _ hx,sub _ hy,rfl⟩

theorem earlier_graph (v : levels M θ H) (o : M.Ordinal θ)
    (ik : M.InfiniteCard k) (l : M.mem k (M.succ θ)) (p : M.mem a k) :
    ∃ F, M.mem F (M.app H θ) ∧
      ∀ b, M.mem b a → ∀ w, M.atPair F b w ↔ w = M.app H b := by
  have la := below_top (below_le o l p)
  have sub := v.ordinals o la
  obtain ⟨B,m⟩ := v.1
  obtain ⟨F,h⟩ := M.relate a (M.app H a) (M.env H)
    (fun s => M.atPair (s 2) (s 0) (s 1)) (by int16410)
  change M.Rel a (M.app H a) F (M.atPair H) at h
  have f : M.mem F (M.app H k) := by
    apply small_product_subset v o ik l p
    intro t ht
    obtain ⟨x,y,hx,hy,rfl⟩ := h.1 _ ht
    exact ⟨_,_,sub _ hx,hy,rfl⟩
  refine ⟨_,v.sub_top o l _ f,fun b ba w => ?_⟩
  constructor
  · intro edge
    obtain ⟨x,y,_,hy,e⟩ := h.1 _ edge
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact (map_at m ((h.2 _ _ ba hy).mp edge)).symm
  · rintro rfl
    exact (h.2 _ _ ba (level_mem v la ba)).mpr (m.2 _ (below_top (below_le o la ba))).2

end IU13B1.Large.Emb
