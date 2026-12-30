import RelaySelectedAtomicImageNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Copy the chart graphs over the original index set. Transfer the
composition equations on their full image domains, then restrict the
target to the union of the copied ranges. -/
theorem actual_selected_mount_image {δ W Y p T L I O J C B L' J' : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (el : Elementary M (M.app W δ) Y p) (ty : M.isTrans Y)
    (tx : M.mem T (M.app W δ)) (lm : M.Map L I (M.app W δ))
    (d : ActualDirectedElementaryDiagram M I O L J)
    (mt : ActualDirectedLimitMount M I O L J T C B)
    (leq : ∀ s, M.mem s I → M.app L' s = M.app p (M.app L s))
    (jeq : ∀ s t g, M.mem s I → M.mem t I → M.atPair O s t → StageArrow M J' s t g →
      ∃ f, StageArrow M J s t f ∧ g = M.app p f) :
    ∃ U C' B', M.sub U (M.app p T) ∧ ActualDirectedLimitMount M I O L' J' U C' B' ∧
      ∀ s, M.mem s I → M.app B' s = M.app p (M.app B s) := by
  have tr := v.trans h.1.1 (at_top _ _)
  have bx s (si : M.mem s I) :=
    rank_map_mem h v (lm.2 _ si).1 tx (mt.stage _ si).1.map
  have bm : M.Map B I (M.app W δ) :=
    ⟨mt.maps.1,fun _ si => ⟨bx _ si,(mt.maps.2 _ si).2⟩⟩
  obtain ⟨B',bm',read⟩ := selected_compose bm el.1
  have stage s (si : M.mem s I) :
      AttemptAtomic M (M.app B' s) (M.app L' s) (M.app p T) := by
    rw [read _ si,leq _ si]
    exact actual_selected_atomic_image el tr ty (lm.2 _ si).1 tx (bx _ si) (mt.stage _ si)
  obtain ⟨U,cut⟩ := M.cut (M.app p T) (M.env B')
    (fun z => ∃ s b x, M.atPair (z 1) s b ∧ M.atPair b x (z 0)) (by sets16410)
  change ∀ y, M.mem y U ↔ M.mem y (M.app p T) ∧
    ∃ s b x, M.atPair B' s b ∧ M.atPair b x y at cut
  refine ⟨U,Y,B',fun _ yu => ((cut _).mp yu).1,⟨bm',?_,?_,?_⟩,read⟩
  · intro s si
    have atom := stage _ si
    have into : M.Map (M.app B' s) (M.app L' s) U := by
      refine ⟨atom.1.map.1,?_⟩
      intro x xs
      have hit := atom.1.map.2 _ xs
      exact ⟨(cut _).mpr ⟨hit.1,s,_,x,(bm'.2 _ si).2,hit.2⟩,hit.2⟩
    exact ⟨LevyGraph.of_map into,atom.2⟩
  · intro s t g x si ti st ar xs
    obtain ⟨f,old,rfl⟩ := jeq _ _ _ si ti st ar
    have fm := (d.admissible _ _ _ si ti st old).1
    have fx := rank_map_mem h v (lm.2 _ si).1 (lm.2 _ ti).1 fm
    have moved := actual_selected_composition_image el tr ty (lm.2 _ si).1 (lm.2 _ ti).1 tx
      fx (bx _ ti) (bx _ si) fm (mt.stage _ ti).1.map (mt.stage _ si).1.map
      (fun _ xl => (mt.commute _ _ _ _ si ti st old xl).symm)
    rw [leq _ si] at xs
    rw [read _ ti,read _ si]
    exact (moved _ xs).symm
  · intro y yu
    obtain ⟨_,s,b,x,sb,xy⟩ := (cut _).mp yu
    have si := (pair_domain bm' sb).1
    rw [← map_at bm' sb] at xy
    have m := (stage _ si).1.map
    exact ⟨s,x,si,(pair_domain m xy).1,map_at m xy⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
