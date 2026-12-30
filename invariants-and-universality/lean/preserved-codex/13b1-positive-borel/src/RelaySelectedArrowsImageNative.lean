import RelaySelectedFactorImageNative
import RelaySelectedQuotientImageNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Keep the support indices fixed and image the three stage rosters and
each arrow. The transferred factor codes identify the resulting arrows
with the elementary factors of the image quotients. -/
theorem actual_selected_arrows_image
    {δ W η R p A ℓ K I O N D P F L J Q S D' P' F' : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (h' : Inaccessible M η) (v' : levels M η R)
    (pre : Elementary M (M.app W δ) (M.app R η) p)
    (ax : M.mem A (M.app W δ)) (a0 : ∃ b, M.mem b A)
    (seeds : SelectedShortSeeds M ℓ K I O N D P F (M.app W δ))
    (old : SelectedDiagram M (M.app W δ) I O D P F A L J Q S)
    (new : SelectedShortSeeds M ℓ (M.app p K) I O N D' P' F' (M.app R η))
    (de : ∀ s, M.mem s I → M.app D' s = M.app p (M.app D s))
    (pe : ∀ z, M.mem z O → M.app P' z = M.app p (M.app P z))
    (fe : ∀ s, M.mem s I → M.app F' s = M.app p (M.app F s)) :
    ∃ L' J' Q' S',
      SelectedDiagram M (M.app R η) I O D' P' F' (M.app p A) L' J' Q' S' ∧
      (∀ s, M.mem s I → M.app L' s = M.app p (M.app L s)) ∧
      (∀ s, M.mem s I → M.app Q' s = M.app p (M.app Q s)) ∧
      (∀ s, M.mem s I → M.app S' s = M.app p (M.app S s)) ∧
      ∀ s t g, M.mem s I → M.mem t I → M.atPair O s t → StageArrow M J' s t g →
        ∃ f, StageArrow M J s t f ∧ g = M.app p f := by
  have tw := v.trans h.1.1 (at_top _ _)
  have tr := v'.trans h'.1.1 (at_top _ _)
  obtain ⟨b,ba⟩ := a0
  have nonempty : ∃ x, M.mem x (M.app p A) :=
    ⟨_,(pre.mem_iff (tw _ ax _ ba) ax).mpr ba⟩
  obtain ⟨L',lm,le⟩ := selected_compose old.models pre.1
  obtain ⟨Q',qm,qe⟩ := selected_compose old.quotients pre.1
  obtain ⟨S',sm,se⟩ := selected_compose old.stocks pre.1
  have rows i (ii : M.mem i I) : M.isTrans (M.app L' i) ∧
      ExactSeedQuotient M (M.app D' i) (M.app F' i) (M.app p A)
        (M.app S' i) (M.app L' i) (M.app Q' i) := by
    rw [le _ ii,de _ ii,fe _ ii,se _ ii,qe _ ii]
    exact ⟨pre.map_trans tr (old.models.2 _ ii).1 (old.rows _ ii).1,
      actual_selected_quotient_image h v h' v' pre (seeds.coordinates.domains.2 _ ii).1
        (seeds.filters.2 _ ii).1 ax (old.stocks.2 _ ii).1 (old.models.2 _ ii).1
        (old.quotients.2 _ ii).1 (old.rows _ ii).2⟩
  obtain ⟨U,rr⟩ := M.relate O (M.app R η) (push J (M.env p))
    (fun z => ∃ f, M.atPair (z 2) (z 0) f ∧ M.atPair (z 3) f (z 1)) (by sets16410)
  change M.Rel O (M.app R η) U (fun z g => ∃ f, M.atPair J z f ∧ M.atPair p f g) at rr
  obtain ⟨J',jm,jr⟩ := select rr (by
    intro z zo
    obtain ⟨s,t,si,ti,rfl⟩ := seeds.coordinates.edges _ zo
    obtain ⟨f,ar⟩ := old.diagram.arrow _ _ si ti zo
    have fm := (old.diagram.admissible _ _ _ si ti zo ar).1
    have fx := rank_map_mem h v (old.models.2 _ si).1 (old.models.2 _ ti).1 fm
    obtain ⟨_,rfl,zf⟩ := ar
    exact ⟨_,(pre.1.2 _ fx).1,f,zf,(pre.1.2 _ fx).2⟩)
  have image s t g (st : M.atPair O s t) (ar : StageArrow M J' s t g) :
      ∃ f, StageArrow M J s t f ∧ g = M.app p f := by
    obtain ⟨_,rfl,zg⟩ := ar
    obtain ⟨f,zf,fg⟩ := jr (M.ordered s t) st
    exact ⟨f,⟨_,rfl,zf⟩,(map_at jm zg).symm.trans (map_at pre.1 fg).symm⟩
  have certify s t g (si : M.mem s I) (ti : M.mem t I) (st : M.atPair O s t)
      (ar : StageArrow M J' s t g) :
      Elementary M (M.app L' s) (M.app L' t) g ∧
      SeedFactorCode M (M.app P' (M.ordered s t)) (M.app Q' s) (M.app Q' t) g := by
    obtain ⟨f,af,rfl⟩ := image _ _ _ st ar
    have fm := (old.diagram.admissible _ _ _ si ti st af).1
    have xs := (old.models.2 _ si).1
    have xt := (old.models.2 _ ti).1
    have fx := rank_map_mem h v xs xt fm
    have gm : M.Map (M.app p f) (M.app L' s) (M.app L' t) := by
      rw [le _ si,le _ ti]
      exact elementary_literal_map_image pre tw tr xs xt fx fm
    have code : SeedFactorCode M (M.app P' (M.ordered s t))
        (M.app Q' s) (M.app Q' t) (M.app p f) := by
      rw [pe _ st,qe _ si,qe _ ti]
      exact actual_selected_factor_image pre tw tr (seeds.coordinates.projections.2 _ st).1
        (old.quotients.2 _ si).1 (old.quotients.2 _ ti).1 fx (old.factors _ _ _ si ti st af)
    obtain ⟨_,_,_,pm,_⟩ := new.coordinates.read _ _ si ti st
    obtain ⟨k,el,read⟩ := intrinsic_seed_factor_elementary (rows _ si).2 (rows _ ti).2
      (new.ultra _ si) (new.ultra _ ti) nonempty pm (new.pull _ _ si ti st)
    have kc := (seed_factor_code_iff (rows _ si).2 (rows _ ti).2 pm el.1).mpr read
    have eq := seed_factor_code_unique code kc gm el.1
    exact ⟨eq.symm ▸ el,code⟩
  refine ⟨L',J',Q',S',⟨lm,qm,sm,rows,?_,fun _ _ _ si ti st ar =>
    (certify _ _ _ si ti st ar).2⟩,le,qe,se,fun _ _ _ _ _ st ar => image _ _ _ st ar⟩
  refine ⟨fun _ si => (rows _ si).1,?_,?_,?_,?_⟩
  · intro s t _ _ st
    exact ⟨_,M.ordered s t,rfl,(jm.2 _ st).2⟩
  · exact fun _ _ _ si ti st ar => (certify _ _ _ si ti st ar).1
  · intro s t f g ff gg
    obtain ⟨_,rfl,hf⟩ := ff
    obtain ⟨_,rfl,hg⟩ := gg
    exact (map_at jm hf).symm.trans (map_at jm hg)
  · intro s t u f g k si ti ui st tu ff gg kk
    have c := new.coordinates
    have su := c.order.transitive _ _ _ st tu
    obtain ⟨_,_,_,pm,_⟩ := c.read _ _ si ti st
    obtain ⟨_,_,_,pm',_⟩ := c.read _ _ ti ui tu
    obtain ⟨_,_,_,pm'',_⟩ := c.read _ _ si ui su
    have a₁ := certify _ _ _ si ti st ff
    have a₂ := certify _ _ _ ti ui tu gg
    have a₃ := certify _ _ _ si ui su kk
    exact actual_selected_seed_factor_cocycle (rows _ si).2 (rows _ ti).2 (rows _ ui).2
      pm pm' pm'' (c.cocycle si ti ui st tu)
      a₁.1.1 a₂.1.1 a₃.1.1 a₁.2 a₂.2 a₃.2

end IU13B2.Dyadic.InternalTree.Loom.RankSets
