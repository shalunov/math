import RelayAlignedScalarNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

private def AlignedValue (M : ZFCModel.{0}) (Q B p Z x y : M.obj) :=
  ∃ s g q b t u z, M.atPair Q s q ∧ M.atPair B s b ∧ M.atPair Z s z ∧
    M.atPair q g t ∧ M.atPair b t x ∧ M.atPair p g u ∧ M.atPair u z y

/-- Glue the scalar evaluations directly into p(A) on the given
transitive successor. No copied limit or chart roster is an input. -/
theorem actual_aligned_values
    {δ W X Y p A κ ℓ I O N D P F L J Q S T C B Z : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (el : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (M.app W δ) X) (ax : M.mem A (M.app W δ)) (a0 : ∃ a, M.mem a A)
    (sds : SelectedShortSeeds M ℓ κ I O N D P F (M.app W δ))
    (d : SelectedDiagram M (M.app W δ) I O D P F A L J Q S)
    (mt : ActualDirectedLimitMount M I O L J T C B)
    (zm : M.Map Z I Y)
    (sec : ∀ s, M.mem s I → M.mem (M.app Z s) (M.app p (M.app D s)) ∧
      SeedSection M p (M.app D s) (M.app Z s) (M.app F s))
    (project : ∀ s t, M.mem s I → M.mem t I → M.atPair O s t →
      M.app (M.app p (M.app P (M.ordered s t))) (M.app Z t) = M.app Z s) :
    ∃ k, Elementary M T (M.app p A) k ∧ ∀ s, M.mem s I → ∀ g, M.mem g (M.app S s) →
      M.app k (M.app (M.app B s) (M.app (M.app Q s) g)) = M.app (M.app p g) (M.app Z s) := by
  have c := sds.coordinates
  have row s (si : M.mem s I) := (d.rows _ si).2
  have dx s (si : M.mem s I) := inc _ (c.domains.2 _ si).1
  have gx s (si : M.mem s I) g (gs : M.mem g (M.app S s)) :=
    tx _ (inc _ (d.stocks.2 _ si).1) _ gs
  have moved s (si : M.mem s I) g (gs : M.mem g (M.app S s)) :=
    elementary_literal_map_image el tx ty (dx _ si) (inc _ ax) (gx _ si _ gs)
      (((row _ si).stock _).mp gs)
  have scalar s (si : M.mem s I) :=
    actual_aligned_scalar h v el tx ty inc ax a0 (c.domains.2 _ si).1 (d.stocks.2 _ si).1
      (sec _ si).1 (sec _ si).2 (sds.ultra _ si) (row _ si)
  obtain ⟨R,rel⟩ := M.relate T (M.app p A) (push Q (push B (push p (M.env Z))))
    (fun z => AlignedValue M (z 2) (z 3) (z 4) (z 5) (z 0) (z 1))
    (by unfold AlignedValue; sets16410)
  change M.Rel T (M.app p A) R (AlignedValue M Q B p Z) at rel
  obtain ⟨k,km,kr⟩ := select rel (by
    intro x xt
    obtain ⟨s,t,si,tl,rfl⟩ := mt.cover _ xt
    obtain ⟨g,gs,rfl⟩ := (row _ si).onto _ tl
    have atz := (moved _ si _ gs).2 _ (sec _ si).1
    exact ⟨_,atz.1,s,g,_,_,_,_,_,(d.quotients.2 _ si).2,(mt.maps.2 _ si).2,
      (zm.2 _ si).2,((row _ si).map.2 _ gs).2,((mt.stage _ si).1.map.2 _ tl).2,
      (el.1.2 _ (gx _ si _ gs)).2,atz.2⟩)
  have pushVal s t g (si : M.mem s I) (ti : M.mem t I) (st : M.atPair O s t)
      (gs : M.mem g (M.app S s)) :
      ∃ l, M.mem l (M.app S t) ∧
        M.app (M.app B t) (M.app (M.app Q t) l) = M.app (M.app B s) (M.app (M.app Q s) g) ∧
        M.app (M.app p l) (M.app Z t) = M.app (M.app p g) (M.app Z s) := by
    obtain ⟨f,ff⟩ := d.diagram.arrow _ _ si ti st
    obtain ⟨_,_,_,pm,_⟩ := c.read _ _ si ti st
    obtain ⟨l,lm,pull⟩ := actual_seed_pull_function pm (((row _ si).stock _).mp gs)
    have ls := ((row _ ti).stock _).mpr lm
    have fm := (d.diagram.admissible _ _ _ si ti st ff).1
    have eq := (seed_factor_code_iff (row _ si) (row _ ti) pm fm).mp
      (d.factors _ _ _ si ti st ff) _ _ gs ls pull
    have px := inc _ (c.projections.2 _ st).1
    have pm' := elementary_literal_map_image el tx ty (dx _ ti) (dx _ si) px pm
    have pull' := elementary_bounded_seed_pull_image el tx ty px (gx _ si _ gs) (gx _ ti _ ls) pull
    refine ⟨l,ls,?_,?_⟩
    · rw [← eq,mt.commute _ _ _ _ si ti st ff ((row _ si).map.2 _ gs).1]
    · rw [seed_pull_function_read pm' (moved _ si _ gs) (moved _ ti _ ls) pull' (sec _ ti).1,
        project _ _ si ti st]
  have eval s (si : M.mem s I) g (gs : M.mem g (M.app S s)) :
      M.app k (M.app (M.app B s) (M.app (M.app Q s) g)) = M.app (M.app p g) (M.app Z s) := by
    have xt := ((mt.stage _ si).1.map.2 _ ((row _ si).map.2 _ gs).1).1
    obtain ⟨t,l,q,b,u,a,z,tq,tb,tz,lq,bx,la,az⟩ := kr _ xt
    have ti := (pair_domain zm tz).1
    rw [← map_at d.quotients tq] at lq
    have ls := (pair_domain (row _ ti).map lq).1
    rw [← map_at mt.maps tb,← map_at (row _ ti).map lq] at bx
    rw [← map_at el.1 la,← map_at zm tz] at az
    obtain ⟨r,ri,sr,tr⟩ := c.order.directed _ _ si ti
    obtain ⟨g',gr,bg,pg⟩ := pushVal _ _ _ si ri sr gs
    obtain ⟨l',lr,bl,pl⟩ := pushVal _ _ _ ti ri tr ls
    have same := (bl.trans (map_at (mt.stage _ ti).1.map bx)).trans bg.symm
    have m := mt.stage _ ri
    have eq := (m.2 _ _ _ _ (m.1.map.2 _ ((row _ ri).map.2 _ lr).1).2
      (m.1.map.2 _ ((row _ ri).map.2 _ gr).1).2).1.mpr same
    obtain ⟨u',_,val⟩ := scalar _ ri
    exact (map_at (moved _ ti _ ls) az).symm.trans
      (pl.symm.trans ((val _ lr).symm.trans ((congrArg (M.app u') eq).trans ((val _ gr).trans pg))))
  have bd s (si : M.mem s I) := v.trans h.1.1 (at_top _ _) _ (d.models.2 _ si).1
  refine ⟨k,actual_directed_commuting_copy_elementary c.order d.diagram mt d.models bd c.start km ?_,eval⟩
  intro s si
  obtain ⟨u,ue,val⟩ := scalar _ si
  refine ⟨u,ue,?_⟩
  intro t tl
  obtain ⟨g,gs,rfl⟩ := (row _ si).onto _ tl
  exact (val _ gs).trans (eval _ si _ gs).symm

end IU13B2.Dyadic.InternalTree.Loom.RankSets
