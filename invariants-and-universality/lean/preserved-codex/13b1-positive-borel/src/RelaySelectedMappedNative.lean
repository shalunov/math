import RelaySelectedLiftNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- The full diagram on the old support indices, the actual union of
its chart images in p(T), and the induced map on the transitive successor. -/
structure SelectedMapped (M : ZFCModel.{0})
    (X' κ ℓ A p I O N D P F L J Q S T B f D' P' F' L' J' Q' S' U C' B' k f' c : M.obj) :
    Prop where
  seeds : SelectedShortSeeds M ℓ (M.app p κ) I O N D' P' F' X'
  diagram : SelectedDiagram M X' I O D' P' F' (M.app p A) L' J' Q' S'
  domains : ∀ s, M.mem s I → M.app D' s = M.app p (M.app D s)
  projections : ∀ z, M.mem z O → M.app P' z = M.app p (M.app P z)
  filters : ∀ s, M.mem s I → M.app F' s = M.app p (M.app F s)
  models : ∀ s, M.mem s I → M.app L' s = M.app p (M.app L s)
  quotients : ∀ s, M.mem s I → M.app Q' s = M.app p (M.app Q s)
  stocks : ∀ s, M.mem s I → M.app S' s = M.app p (M.app S s)
  arrows : ∀ s t g, M.mem s I → M.mem t I → M.atPair O s t → StageArrow M J' s t g →
    ∃ u, StageArrow M J s t u ∧ g = M.app p u
  sub : M.sub U (M.app p T)
  mount : ActualDirectedLimitMount M I O L' J' U C' B'
  charts : ∀ s, M.mem s I → M.app B' s = M.app p (M.app B s)
  lift : SelectedLift M A T U f p I S B Q B' Q' k f' c
  points : ∀ x, M.mem x T → M.app k x = M.app p x
  input : ∀ x, M.mem x A → M.app c x = M.app p (M.app f x)

/-- Copy the entire chosen family under an arbitrary elementary map
of ranks, constructing all target charts, factor codes and mounts. -/
theorem actual_selected_mapped {δ W η R' p H κ ℓ θ A R Y j I O N D P F L J Q S T C B f : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (h' : Inaccessible M η) (v' : levels M η R')
    (pre : Elementary M (M.app W δ) (M.app R' η) p)
    (ax : M.mem A (M.app W δ)) (a0 : ∃ b, M.mem b A)
    (orig : SelectedOriginal M (M.app W δ) H κ ℓ θ A R Y j I O N D P F L J Q S T C B f)
    (kx : M.mem κ (M.app W δ)) :
    ∃ D' P' F' L' J' Q' S' U C' B' k f' c,
      SelectedMapped M (M.app R' η) κ ℓ A p I O N D P F L J Q S T B f
        D' P' F' L' J' Q' S' U C' B' k f' c := by
  have tw := v.trans h.1.1 (at_top _ _)
  have tr := v'.trans h'.1.1 (at_top _ _)
  have old := orig.diagrams
  obtain ⟨D',P',F',seeds,de,pe,fe⟩ := actual_selected_seeds_image h v h' v' pre pre tw tr
    (fun _ z => z) (fun _ z => z) kx orig.seeds (fun _ _ => rfl)
  obtain ⟨L',J',Q',S',new,le,qe,se,je⟩ :=
    actual_selected_arrows_image h v h' v' pre ax a0 orig.seeds old seeds de pe fe
  obtain ⟨U,C',B',sub,mt,be⟩ :=
    actual_selected_mount_image h v pre tr orig.small old.models old.diagram orig.mount le je
  obtain ⟨k,f',c,lift⟩ := actual_selected_lift h v h' v' pre ax a0 orig pre tw
    (fun _ z => z) (fun _ _ _ _ => rfl) seeds new de pe fe se mt
  have points x (xt : M.mem x T) : M.app k x = M.app p x := by
    obtain ⟨s,y,si,yl,rfl⟩ := orig.mount.cover _ xt
    obtain ⟨g,gs,rfl⟩ := (old.rows _ si).2.onto _ yl
    have lx := (old.models.2 _ si).1
    have qx := (old.quotients.2 _ si).1
    have gx := tw _ (old.stocks.2 _ si).1 _ gs
    have bx := rank_map_mem h v lx orig.small (orig.mount.stage _ si).1.map
    have qgraph := elementary_atPair_image pre tw tr qx gx (tw _ lx _ yl)
      ((old.rows _ si).2.map.2 _ gs).2
    have bmap := (orig.mount.stage _ si).1.map
    have bgraph := elementary_atPair_image pre tw tr bx (tw _ lx _ yl)
      (tw _ orig.small _ (bmap.2 _ yl).1) (bmap.2 _ yl).2
    have qm := elementary_literal_map_image pre tw tr (old.stocks.2 _ si).1 lx qx
      (old.rows _ si).2.map
    have bm := elementary_literal_map_image pre tw tr lx orig.small bx bmap
    rw [lift.represented _ si _ gs,be _ si,qe _ si,map_at qm qgraph,map_at bm bgraph]
  exact ⟨D',P',F',L',J',Q',S',U,C',B',k,f',c,
    ⟨seeds,new,de,pe,fe,le,qe,se,je,sub,mt,be,lift,points,fun _ xa =>
      (lift.square _ xa).1.symm.trans (points _ (orig.arrow.1.2 _ xa).1)⟩⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
