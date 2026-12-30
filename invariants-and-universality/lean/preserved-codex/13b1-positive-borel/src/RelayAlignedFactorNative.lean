import RelayAlignedReadingNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Factor through the edge of the play itself. Values are determined
on every accepted partial graph, including full-stock constants. The
only compatibility test on p and the original extender is unary. -/
theorem actual_aligned_factor
    {δ W H κ ℓ θ A R Y j I K Z V E₁ E₂ G W₀ q T f X Y' p r : M.obj}
    (w : NominalIssuer M δ W H κ ℓ θ A R Y j) (ta : M.isTrans A) (tt : M.isTrans T)
    (fm : M.Map f A T) (a : NominalShortEdge M κ ℓ A j I K Z V E₁ E₂ G W₀ q T f)
    (el : Elementary M X Y' p) (tx : M.isTrans X) (ty : M.isTrans Y')
    (inc : M.sub (M.app W δ) X) (read : NominalSeedReading M ℓ I K E₁ p r Y') :
    ∃ U k, M.Map U I Y' ∧ (∀ s, M.mem s I → SeedPullFunc M s r (M.app U s)) ∧
      Elementary M T (M.app p A) k ∧
      (∀ g s, M.mem (M.ordered g s) W₀ →
        M.app k (M.app q (M.ordered g s)) = M.app (M.app p g) (M.app U s)) ∧
      (∀ x, M.mem x A → M.app k (M.app f x) = M.app p x) ∧
      ∀ u, M.Map u T (M.app p A) → (∀ g s, M.mem (M.ordered g s) W₀ →
        M.app u (M.app q (M.ordered g s)) = M.app (M.app p g) (M.app U s)) → u = k := by
  obtain ⟨O,N,D,P,F,L,J,Q,S,C,B,o,c⟩ := actual_aligned_chosen w ta tt fm a
  obtain ⟨U,um,us,test,sec,project⟩ := actual_aligned_readings w o c el tx ty inc read
  obtain ⟨k,ke,val⟩ := actual_aligned_values w.h w.v el tx ty inc w.ax w.a0
    o.seeds o.diagrams o.mount um sec project
  have co := o.seeds.coordinates
  have tr := w.r.trans w.θo (at_top _ _)
  have sub : M.sub (M.app W δ) (M.app R θ) := by
    rw [← w.r.agree w.v w.θo (below_top w.δθ) (at_top _ _)]
    exact w.r.mono w.θo (at_top _ _) w.δθ
  obtain ⟨b,ba⟩ := w.a0
  have eval g s (gs : M.mem (M.ordered g s) W₀) :
      M.app k (M.app q (M.ordered g s)) = M.app (M.app p g) (M.app U s) := by
    obtain ⟨l,t,E,V',_,si,gg,ev,sv,eq⟩ := (c.reps _).mp gs
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    rw [← map_at c.table ev] at sv
    have sj := ((c.read₁ _ _ gg.1).mp sv).2
    have sp := (test _ si _ gg.1).mp sj
    have dx := (co.domains.2 _ si).1
    obtain ⟨g₀,gm,hit,miss,old⟩ :=
      actual_selected_partial_family w.h w.v w.el tr w.ty sub c.domain w.ax dx ba gg
    obtain ⟨g₁,gm',hit',miss',new⟩ :=
      actual_selected_partial_family w.h w.v el tx ty inc c.domain w.ax dx ba gg
    have same := M.map_ext gm gm' (by
      intro x xd
      by_cases xe : M.mem x E
      · rw [hit _ xd xe,hit' _ xd xe]
      · rw [miss _ xd xe,miss' _ xd xe])
    subst g₁
    have g₀s := ((o.diagrams.rows _ si).2.stock _).mpr gm
    obtain ⟨rep,repEq⟩ := c.scalar _ si _ g₀s
    have big : PartialFunctionOn M K A g₀ (M.app D s) :=
      ⟨fun _ z => (c.tuples _).mpr ⟨_,(co.lengths.2 _ si).1,(co.stock _ si _).mp z⟩,LevyGraph.of_map gm⟩
    have full := (o.sections _ si).1
    have eq : M.app q (M.ordered g s) = M.app q (M.ordered g₀ s) :=
      (c.atomic _ _ gs rep true).mp ((actual_selected_binary w.h w.v w.el tr w.ty sub
        c.domain w.ax c.sourcePairs c.targetPairs c.table₂ c.read₂ si si gg big sj full true).mpr
          (old _ sj full).symm)
    rw [eq,repEq,val _ si _ g₀s,new _ sp (sec _ si).1]
  refine ⟨U,k,um,us,ke,eval,?_,?_⟩
  · intro x xa
    have si := co.start
    obtain ⟨g,cg⟩ := intrinsic_seed_constant_map (D := M.app D M.empty) xa
    have dx := (co.domains.2 _ si).1
    have gx := inc _ (rank_map_mem w.h w.v dx w.ax cg.1.map)
    have cp := actual_selected_constant_image el tx ty (inc _ dx) (inc _ w.ax) gx xa cg
    have gs := ((o.diagrams.rows _ si).2.stock _).mpr cg.1.map
    rw [o.constants _ si _ _ xa cg,val _ si _ gs,map_at cp.1.map (cp.2 _ (sec _ si).1)]
  · intro u mu ur
    apply M.map_ext mu ke.1
    intro x xt
    obtain ⟨y,yw,rfl⟩ := a.onto _ xt
    obtain ⟨g,s,_,_,_,_,_,_,_,rfl⟩ := (a.reps _).mp yw
    exact (ur _ _ yw).trans (eval _ _ yw).symm

end IU13B2.Dyadic.InternalTree.Loom.RankSets
