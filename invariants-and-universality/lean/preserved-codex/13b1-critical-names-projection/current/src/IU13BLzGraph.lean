import IU13BLzVertical

/-! The Borel graph forces every resulting cluster point above x to
have value f(x). No completeness of the external carrier is used. -/
namespace IU13B.ModelBT.Line.Lz
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {L : Line M} {t b P T g f A V X F K x : M.obj}

theorem graph_map (hp : M.Product L.X L.X P) (hf : M.Map f L.X L.X) :
    ∃ g, M.Map g L.X P ∧ ∀ x, M.mem x L.X → M.atPair g x (M.ordered x (M.app f x)) := by
  obtain ⟨g,h⟩ := M.relate L.X P (M.env f) (fun a =>
    ∃ y, M.atPair (a 2) (a 0) y ∧ a 1 = M.ordered (a 0) y) (by int16410)
  change M.Rel L.X P g (fun x z => ∃ y, M.atPair f x y ∧ z = M.ordered x y) at h
  obtain ⟨m,j⟩ := h.map (fun x hx =>
    ⟨_,(hp _).mpr ⟨_,_,hx,(hf.2 _ hx).1,rfl⟩,⟨_,(hf.2 _ hx).2,rfl⟩,
      fun _ _ ⟨_,a,q⟩ => q.trans (congrArg (M.ordered x) (map_at hf a).symm)⟩)
  refine ⟨g,m,fun x hx => ?_⟩
  obtain ⟨y,e,r⟩ := j x hx
  rw [map_at hf e,← r]
  exact (m.2 _ hx).2

theorem x_bound (l : L.Valid) :
    ∃ K, Book M M.omega L.X K ∧ ∀ F, Linked M L.X F → Hits M K F →
      (∃ D a, M.mem D F ∧ M.mem a L.X ∧ ∀ v, M.mem v D → L.lt a v) ∧
      (∃ D a, M.mem D F ∧ M.mem a L.X ∧ ∀ v, M.mem v D → L.lt v a) := by
  obtain ⟨i,h⟩ := M.relate L.X L.X (M.env L.X) (fun s => s 1 = s 0) (by int16410)
  obtain ⟨m,u⟩ := h.map fun x hx => ⟨x,hx,rfl,fun _ _ e => e⟩
  change ∀ v, M.mem v L.X → M.app i v = v at u
  obtain ⟨K,k,r⟩ := bounding_book l m
  refine ⟨K,k,fun F linked hit => ?_⟩
  obtain ⟨⟨D,a,d,y,p⟩,⟨E,c,e,z,q⟩⟩ := r F hit
  refine ⟨⟨D,a,d,y,fun v hv => ?_⟩,⟨E,c,e,z,fun v hv => ?_⟩⟩
  · rw [← u v (linked.2.1 D d v hv)]
    exact p _ hv
  · rw [← u v (linked.2.1 E e v hv)]
    exact q _ hv

theorem cluster_on_graph (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (hp : M.Product L.X L.X P) (hf : M.Map f L.X L.X)
    (h : BorelSquare M P t f) :
    ∃ J, Book M M.omega L.X J ∧ ∀ F A K, Side M L.X A K F → Hits M J F →
    ∀ x, M.mem x L.X → LimitAt M t F x → Vertical M t F f x (M.app f x) := by
  obtain ⟨T,tp⟩ := square_topology M P t
  obtain ⟨g,hg,r⟩ := graph_map (L := L) hp hf
  obtain ⟨I,m,w⟩ := graph_detect l top hp tp hg h
  obtain ⟨B,d,z⟩ := bounding_book l hf
  obtain ⟨J,j,u,v⟩ := join_books m d
  refine ⟨J,j,fun F A K s hit y hy n => ?_⟩
  obtain ⟨q,hq,b'⟩ := vertical_limit l top hf s hy n (z _ (hit_sub hit v))
  obtain ⟨D,p,c⟩ := w F _ s.link (hit_sub hit u) ((hp _).mpr ⟨y,q,hy,hq,rfl⟩)
    (pair_cluster tp s b' r)
  obtain ⟨x,a,_⟩ := s.link.2.2 D D p p
  have hx := s.link.2.1 _ p _ a
  have point : M.atPair f y q := (c _ a).mp ⟨_,r _ hx,(hf.2 _ hx).2⟩
  rw [map_at hf point]
  exact b'

end IU13B.ModelBT.Line.Lz
