import RelayInclusionSeedGraphsNative
import RelayAlignedOldDiagramNative
import RelayAlignedOldScalarNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {V M : ZFCModel.{0}}

private def OldValue (M : ZFCModel.{0}) (S q p Z x y : M.obj) :=
  ∃ s g u H z w, M.atPair S s H ∧ M.mem g H ∧ w = M.ordered g s ∧
    M.atPair q w x ∧ M.atPair Z s z ∧ M.atPair p g u ∧ M.atPair u z y

/-- The scalar domains and quotient graphs remain in V. Only the
evaluating map and its relabeled seeds are allowed to be new. -/
theorem actual_aligned_old_values
    {δ W H κ ℓ θ A R Y j I O N D P F L J Q S T C B f K Z V₀ E₁ E₂ G W₀ q : V.obj}
    {X Y' p U : M.obj}
    (e : Inclusion V M) (w : NominalIssuer V δ W H κ ℓ θ A R Y j)
    (o : SelectedOriginal V (V.app W δ) H κ ℓ θ A R Y j I O N D P F L J Q S T C B f)
    (c : SelectedShortCarrier V (V.app W δ) κ A I D S Q B T f j K Z V₀ E₁ E₂ G W₀ q)
    (el : Elementary M X Y' p) (tx : M.isTrans X) (ty : M.isTrans Y')
    (inc : M.sub (e.j (V.app W δ)) X) (um : M.Map U (e.j I) Y')
    (sec : ∀ s, V.mem s I → M.mem (M.app U (e.j s)) (M.app p (e.j (V.app D s))) ∧
      ∀ a, V.sub a (V.app D s) →
        (V.mem a (V.app F s) ↔ M.mem (M.app U (e.j s)) (M.app p (e.j a))))
    (project : ∀ s t, V.mem s I → V.mem t I → V.atPair O s t →
      M.app (M.app p (e.j (V.app P (V.ordered s t)))) (M.app U (e.j t)) = M.app U (e.j s)) :
    ∃ k, Elementary M (e.j T) (M.app p (e.j A)) k ∧ ∀ s, V.mem s I →
      ∀ g, V.mem g (V.app S s) →
        M.app k (e.j (V.app q (V.ordered g s))) = M.app (M.app p (e.j g)) (M.app U (e.j s)) := by
  have co := o.seeds.coordinates
  have d := o.diagrams
  have low u (ur : V.mem u (V.app W δ)) := inc _ ((e.mem _ _).mpr ur)
  have row s (si : V.mem s I) := (d.rows _ si).2
  have dx s (si : V.mem s I) := low _ (co.domains.2 _ si).1
  have gx s (si : V.mem s I) g (gs : V.mem g (V.app S s)) :=
    low _ (w.v.trans w.h.1.1 (at_top _ _) _ (d.stocks.2 _ si).1 _ gs)
  have moved s (si : V.mem s I) g (gs : V.mem g (V.app S s)) :=
    elementary_literal_map_image el tx ty (dx _ si) (low _ w.ax) (gx _ si _ gs)
      (lift_map e (((row _ si).stock _).mp gs))
  have scalar s (si : V.mem s I) := actual_aligned_old_scalar e w.h w.v el tx ty inc
    w.ax (co.domains.2 _ si).1 (row _ si) (sec _ si).1 (sec _ si).2 w.a0
    (d.stocks.2 _ si).1 (o.seeds.ultra _ si)
  obtain ⟨R₀,rel⟩ := M.relate (e.j T) (M.app p (e.j A))
    (push (e.j S) (push (e.j q) (push p (M.env U))))
    (fun z => OldValue M (z 2) (z 3) (z 4) (z 5) (z 0) (z 1))
    (by unfold OldValue; sets16410)
  change M.Rel (e.j T) (M.app p (e.j A)) R₀ (OldValue M (e.j S) (e.j q) p U) at rel
  obtain ⟨k,km,kr⟩ := select rel (by
    intro x xt
    obtain ⟨x₀,x₀t,rfl⟩ := (e.members _ _).mp xt
    obtain ⟨s,t,si,tl,rfl⟩ := o.mount.cover _ x₀t
    obtain ⟨g,gs,rfl⟩ := (row _ si).onto _ tl
    obtain ⟨rep,eq⟩ := c.scalar _ si _ gs
    have atz := (moved _ si _ gs).2 _ (sec _ si).1
    rw [← eq]
    exact ⟨_,atz.1,_,_,_,_,_,_,(e.graph _ _ _).mpr (d.stocks.2 _ si).2,
      (e.mem _ _).mpr gs,e.ordered _ _,(e.graph _ _ _).mpr (c.map.2 _ rep).2,
      (um.2 _ ((e.mem _ _).mpr si)).2,(el.1.2 _ (gx _ si _ gs)).2,atz.2⟩)
  have pushVal s t g (si : V.mem s I) (ti : V.mem t I) (st : V.atPair O s t)
      (gs : V.mem g (V.app S s)) :
      ∃ l, V.mem l (V.app S t) ∧
        V.app q (V.ordered l t) = V.app q (V.ordered g s) ∧
        M.app (M.app p (e.j l)) (M.app U (e.j t)) =
          M.app (M.app p (e.j g)) (M.app U (e.j s)) := by
    obtain ⟨u,ff⟩ := d.diagram.arrow _ _ si ti st
    obtain ⟨_,_,_,pm,_⟩ := co.read _ _ si ti st
    obtain ⟨l,lm,pull⟩ := actual_seed_pull_function pm (((row _ si).stock _).mp gs)
    have ls := ((row _ ti).stock _).mpr lm
    have fm := (d.diagram.admissible _ _ _ si ti st ff).1
    have eq := (seed_factor_code_iff (row _ si) (row _ ti) pm fm).mp
      (d.factors _ _ _ si ti st ff) _ _ gs ls pull
    have px := low _ (co.projections.2 _ st).1
    have pm' := elementary_literal_map_image el tx ty (dx _ ti) (dx _ si) px (lift_map e pm)
    have pull' := elementary_bounded_seed_pull_image el tx ty px (gx _ si _ gs) (gx _ ti _ ls)
      ((actual_inclusion_seed_pull_iff e).mpr pull)
    refine ⟨l,ls,?_,?_⟩
    · rw [(c.scalar _ ti _ ls).2,(c.scalar _ si _ gs).2,← eq,
        o.mount.commute _ _ _ _ si ti st ff ((row _ si).map.2 _ gs).1]
    · rw [seed_pull_function_read pm' (moved _ si _ gs) (moved _ ti _ ls) pull' (sec _ ti).1,
        project _ _ si ti st]
  have eval s (si : V.mem s I) g (gs : V.mem g (V.app S s)) :
      M.app k (e.j (V.app q (V.ordered g s))) =
        M.app (M.app p (e.j g)) (M.app U (e.j s)) := by
    have xt := (e.mem _ _).mpr (c.map.2 _ (c.scalar _ si _ gs).1).1
    obtain ⟨t,l,u,H₀,z,_,th,lh,rfl,qx,tz,lu,uz⟩ := kr _ xt
    obtain ⟨t₀,D₀,rfl,rfl,td⟩ := actual_inclusion_graph_entry e th
    obtain ⟨l₀,ls,rfl⟩ := (e.members _ _).mp lh
    have ti := (pair_domain d.stocks td).1
    rw [← map_at d.stocks td] at ls
    rw [← e.ordered] at qx
    have bx := map_at c.map ((e.graph _ _ _).mp qx)
    rw [← map_at el.1 lu,← map_at um tz] at uz
    obtain ⟨r,ri,sr,tr⟩ := co.order.directed _ _ si ti
    obtain ⟨g',gr,bg,pg⟩ := pushVal _ _ _ si ri sr gs
    obtain ⟨l',lr,bl,pl⟩ := pushVal _ _ _ ti ri tr ls
    have same := (bl.trans bx).trans bg.symm
    rw [(c.scalar _ ri _ lr).2,(c.scalar _ ri _ gr).2] at same
    have m := o.mount.stage _ ri
    have eq := (m.2 _ _ _ _ (m.1.map.2 _ ((row _ ri).map.2 _ lr).1).2
      (m.1.map.2 _ ((row _ ri).map.2 _ gr).1).2).1.mpr same
    obtain ⟨u',_,val⟩ := scalar _ ri
    exact (map_at (moved _ ti _ ls) uz).symm.trans
      (pl.symm.trans ((val _ lr).symm.trans
        ((congrArg (M.app u') (congrArg e.j eq)).trans ((val _ gr).trans pg))))
  obtain ⟨dr,diag,mt⟩ := actual_aligned_old_diagram e co.order d.diagram o.mount d.models
  have lm := lift_map e d.models
  have bd s (si : M.mem s (e.j I)) :=
    trans_image e (w.v.trans w.h.1.1 (at_top _ _)) _ (lm.2 _ si).1
  refine ⟨k,actual_directed_commuting_copy_elementary dr diag mt lm bd
    ((e.mem _ _).mpr co.start) km ?_,eval⟩
  intro s si
  obtain ⟨s₀,si₀,rfl⟩ := (e.members _ _).mp si
  rw [lift_app e d.models si₀,lift_app e o.mount.maps si₀]
  obtain ⟨u,ue,val⟩ := scalar _ si₀
  refine ⟨u,ue,?_⟩
  intro t tl
  obtain ⟨t₀,tl₀,rfl⟩ := (e.members _ _).mp tl
  obtain ⟨g,gs,rfl⟩ := (row _ si₀).onto _ tl₀
  rw [lift_app e (o.mount.stage _ si₀).1.map tl₀,← (c.scalar _ si₀ _ gs).2,val _ gs,eval _ si₀ _ gs]

end IU13B2.Dyadic.InternalTree.Loom.RankSets
