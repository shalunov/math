import RelaySelectedOriginalNative
import RelaySelectedArrowsImageNative
import RelaySelectedMountImageNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- A mounted comparison with its incoming chart. The last property
retains the exact interface to original charts with a further target map. -/
structure SelectedLift (M : ZFCModel.{0})
    (A T U f p I S B Q B' Q' k f' c : M.obj) : Prop where
  elementary : Elementary M T U k
  represented : ∀ i, M.mem i I → ∀ g, M.mem g (M.app S i) →
    M.app k (M.app (M.app B i) (M.app (M.app Q i) g)) =
      M.app (M.app B' i) (M.app (M.app Q' i) (M.app p g))
  unique : ∀ l, M.Map l T U → (∀ i, M.mem i I → ∀ g, M.mem g (M.app S i) →
    M.app l (M.app (M.app B i) (M.app (M.app Q i) g)) =
      M.app (M.app B' i) (M.app (M.app Q' i) (M.app p g))) → l = k
  copiedArrow : Elementary M (M.app p A) U f'
  incoming : Elementary M A U c
  square : ∀ x, M.mem x A →
    M.app k (M.app f x) = M.app c x ∧ M.app c x = M.app f' (M.app p x)
  presentation : DirectedSeedPresentation M A T U f c
  compose : ∀ Z e c₀, Elementary M U Z e →
    (∀ x, M.mem x A → M.app c₀ x = M.app e (M.app f' (M.app p x))) →
    DirectedSeedPresentation M A T Z f c₀

private theorem selected_mount_identity {I O L J T C B X i : M.obj}
    (dr : CodedDirected M I O) (ii : M.mem i I)
    (d : ActualDirectedElementaryDiagram M I O L J)
    (mt : ActualDirectedLimitMount M I O L J T C B)
    (lm : M.Map L I X) (tx : M.isTrans X) :
    ∃ e, Elementary M T T e ∧ ∀ x, M.mem x T → M.app e x = x := by
  obtain ⟨e,r⟩ := M.relate T T (M.env T) (fun q => q 0 = q 1) (by sets16410)
  change M.Rel T T e (fun x y => x = y) at r
  obtain ⟨_,em,read⟩ := select r (fun _ xx => ⟨_,xx,rfl⟩)
  have eval x (xx : M.mem x T) := (read _ xx).symm
  have bd s (si : M.mem s I) : M.sub (M.app L s) X := tx _ (lm.2 _ si).1
  refine ⟨_,actual_directed_commuting_copy_elementary dr d mt lm bd ii em ?_,eval⟩
  intro s si
  exact ⟨_,actual_directed_limit_mount_elementary dr d mt lm bd si,
    fun _ xx => (eval _ ((mt.stage _ si).1.map.2 _ xx).1).symm⟩

/-- Descend the actual scalar readings and compute the incoming chart
on every point of the original successor arrow. -/
theorem actual_selected_lift
    {δ W η R' p H κ ℓ θ A R Y j I O N D P F L J Q S T C B f X Z a D' P' F' L' J' Q' S' U C' B' : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (h' : Inaccessible M η) (v' : levels M η R')
    (pre : Elementary M (M.app W δ) (M.app R' η) p)
    (ax : M.mem A (M.app W δ)) (a0 : ∃ b, M.mem b A)
    (orig : SelectedOriginal M (M.app W δ) H κ ℓ θ A R Y j I O N D P F L J Q S T C B f)
    (issuer : Elementary M X Z a) (tx : M.isTrans X) (inc : M.sub (M.app W δ) X)
    (agree : ∀ s, M.mem s I → ∀ E, M.sub E (M.app D s) → M.app p E = M.app a E)
    (newSeeds : SelectedShortSeeds M ℓ (M.app p κ) I O N D' P' F' (M.app R' η))
    (new : SelectedDiagram M (M.app R' η) I O D' P' F' (M.app p A) L' J' Q' S')
    (de : ∀ s, M.mem s I → M.app D' s = M.app p (M.app D s))
    (pe : ∀ z, M.mem z O → M.app P' z = M.app p (M.app P z))
    (fe : ∀ s, M.mem s I → M.app F' s = M.app a (M.app F s))
    (se : ∀ s, M.mem s I → M.app S' s = M.app p (M.app S s))
    (mt : ActualDirectedLimitMount M I O L' J' U C' B') :
    ∃ k f' c, SelectedLift M A T U f p I S B Q B' Q' k f' c := by
  have tw := v.trans h.1.1 (at_top _ _)
  have tr := v'.trans h'.1.1 (at_top _ _)
  have fix := (actual_selected_omega_fixed pre tw tr (rank_omega_mem h v)).2
  have coords := orig.seeds.coordinates
  have old := orig.diagrams
  have bd s (si : M.mem s I) : M.sub (M.app L s) (M.app W δ) := tw _ (old.models.2 _ si).1
  have bd' s (si : M.mem s I) : M.sub (M.app L' s) (M.app R' η) := tr _ (new.models.2 _ si).1
  have both i (ii : M.mem i I) : CopySeed M (M.app W δ) p A (M.app D i) (M.app S i)
      (M.app L i) (M.app L' i) (M.app Q i) (M.app Q' i) := by
    have dx := (coords.domains.2 _ ii).1
    refine ⟨dx,(old.stocks.2 _ ii).1,X,Z,a,_,issuer,tx,inc _ (rank_power_mem h v dx),
      inc _ (orig.seeds.filters.2 _ ii).1,agree _ ii,(old.rows _ ii).2,?_,orig.seeds.ultra _ ii,?_⟩
    · rw [← de _ ii,← se _ ii,← fe _ ii]
      exact (new.rows _ ii).2
    · rw [← de _ ii,← fe _ ii]
      exact newSeeds.ultra _ ii
  have factors s t u w (si : M.mem s I) (ti : M.mem t I) (edge : M.atPair O s t)
      (su : StageArrow M J s t u) (tw' : StageArrow M J' s t w) :
      ∃ r, M.mem r (M.app W δ) ∧ M.Map r (M.app D t) (M.app D s) ∧
        SeedFactorCode M r (M.app Q s) (M.app Q t) u ∧
        SeedFactorCode M (M.app p r) (M.app Q' s) (M.app Q' t) w := by
    obtain ⟨_,_,_,pm,_⟩ := coords.read _ _ si ti edge
    refine ⟨_,(coords.projections.2 _ edge).1,pm,old.factors _ _ _ si ti edge su,?_⟩
    rw [← pe _ edge]
    exact new.factors _ _ _ si ti edge tw'
  have base := coords.start
  obtain ⟨k,el,read,uniq⟩ := actual_full_directed_copy_from_seed_quotients
    (D := M.app D) (S := M.app S) h v h' v' pre fix ax a0 coords.order base old.diagram
    orig.mount new.diagram mt old.models bd new.models bd' old.quotients new.quotients both factors
  have image x (xa : M.mem x A) := (pre.mem_iff (tw _ ax _ xa) ax).mpr xa
  obtain ⟨b,ba⟩ := a0
  obtain ⟨f',ef',val⟩ := actual_selected_diagonal tr ⟨_,image _ ba⟩ newSeeds new mt
  obtain ⟨c,ec,eval⟩ := actual_elementary_composition orig.arrow el
  have constants x (xa : M.mem x A) :
      ∃ g, M.mem g (M.app S M.empty) ∧
        M.app f x = M.app (M.app B M.empty) (M.app (M.app Q M.empty) g) ∧
        M.app f' (M.app p x) =
          M.app (M.app B' M.empty) (M.app (M.app Q' M.empty) (M.app p g)) := by
    obtain ⟨g,cg⟩ := intrinsic_seed_constant_map (D := M.app D M.empty) xa
    have gs := ((old.rows _ base).2.stock _).mpr cg.1.map
    have moved := actual_selected_constant_image pre tw tr (coords.domains.2 _ base).1
      ax (tw _ (old.stocks.2 _ base).1 _ gs) xa cg
    rw [← de _ base] at moved
    exact ⟨g,gs,orig.constants _ base _ _ xa cg,val _ base _ _ (image _ xa) moved⟩
  have square x (xa : M.mem x A) : M.app c x = M.app f' (M.app p x) := by
    obtain ⟨g,gs,oldg,newg⟩ := constants _ xa
    rw [eval _ xa,oldg,read _ base _ gs,newg]
  have compose : ∀ V e m, Elementary M U V e →
      (∀ x, M.mem x A → M.app m x = M.app e (M.app f' (M.app p x))) →
      DirectedSeedPresentation M A T V f m := by
    intro V e m ee mc
    refine ⟨δ,η,W,R',p,A,I,O,L,J,C,B,_,_,L',J',U,C',B',_,_,Q,Q',_,_,M.empty,e,
      M.app D,M.app S,h,v,h',v',pre,fix,ax,⟨_,ba⟩,coords.order,base,
      old.diagram,orig.mount,new.diagram,mt,old.models,bd,new.models,bd',old.quotients,
      new.quotients,both,factors,ee,?_⟩
    intro x xa
    obtain ⟨g,gs,oldg,newg⟩ := constants _ xa
    exact ⟨_,g,base,gs,oldg,(mc _ xa).trans (congrArg (M.app e) newg)⟩
  obtain ⟨e,ee,id⟩ := selected_mount_identity coords.order base new.diagram mt new.models tr
  exact ⟨k,f',c,⟨el,read,uniq,ef',ec,fun _ xa => ⟨(eval _ xa).symm,square _ xa⟩,
    compose _ _ _ ee (fun _ xa => (square _ xa).trans
      (id _ (ef'.1.2 _ (image _ xa)).1).symm),compose⟩⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
