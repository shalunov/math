import RelayAlignedOldProjectionNative
import RelayAlignedOldValuesNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {V M : ZFCModel.{0}}

/-- A reading of the old unary table at new labels. This quantifies
over exactly V's subsets of K and functions in V's support stock. -/
structure NominalOldReading (e : Inclusion V M) (ℓ I K E₁ : V.obj) (p r Y : M.obj) : Prop where
  labels : M.Map r (e.j ℓ) Y
  read : ∀ s, V.mem s I → ∃ z, SeedPullFunc M (e.j s) r z ∧
    ∀ a, V.sub a K → (V.mem s (V.app E₁ a) ↔ M.mem z (M.app p (e.j a)))

/-- Factor a new p through the included original successor. The
incoming equation follows by evaluating old constants at the new
seeds. The target of the map is the entire p-image of the predecessor. -/
theorem actual_aligned_old_factor
    {δ W H κ ℓ θ A R Y j I K Z V₀ E₁ E₂ G W₀ q T f : V.obj}
    {X Y' p r : M.obj}
    (e : Inclusion V M) (w : NominalIssuer V δ W H κ ℓ θ A R Y j)
    (ta : V.isTrans A) (tt : V.isTrans T) (fm : V.Map f A T)
    (a : NominalShortEdge V κ ℓ A j I K Z V₀ E₁ E₂ G W₀ q T f)
    (el : Elementary M X Y' p) (tx : M.isTrans X) (ty : M.isTrans Y')
    (inc : M.sub (e.j (V.app W δ)) X)
    (read : NominalOldReading e ℓ I K E₁ p r Y') :
    ∃ k, Elementary M (e.j T) (M.app p (e.j A)) k ∧
      ∀ x, V.mem x A → M.app k (e.j (V.app f x)) = M.app p (e.j x) := by
  obtain ⟨O,N,D,P,F,L,J,Q,S,C,B,o,c⟩ := actual_aligned_chosen w ta tt fm a
  have d := o.seeds.coordinates
  have low u (ur : V.mem u (V.app W δ)) := inc _ ((e.mem _ _).mpr ur)
  have sub s (si : V.mem s I) : V.sub (V.app D s) K :=
    fun _ u => (c.tuples _).mpr ⟨_,(d.lengths.2 _ si).1,(d.stock _ si _).mp u⟩
  obtain ⟨Z',rel⟩ := M.relate (e.j I) Y' (push r (push (e.j E₁) (M.env p)))
    (fun v => SeedPullFunc M (v 0) (v 2) (v 1) ∧
      ∀ u b l, M.atPair (v 3) u b → M.atPair (v 4) u l → (M.mem (v 0) b ↔ M.mem (v 1) l))
    (by unfold SeedPullFunc; sets16410)
  change M.Rel (e.j I) Y' Z' (fun s z => SeedPullFunc M s r z ∧
    ∀ u b l, M.atPair (e.j E₁) u b → M.atPair p u l → (M.mem s b ↔ M.mem z l)) at rel
  obtain ⟨U,um,ur⟩ := select rel (by
    intro s si
    obtain ⟨s₀,si₀,rfl⟩ := (e.members _ _).mp si
    obtain ⟨z,zr,ev⟩ := read.read _ si₀
    have sp := (c.read₁ _ _ (sub _ si₀)).mpr ⟨si₀,(o.sections _ si₀).1⟩
    have zd := (ev _ (sub _ si₀)).mp sp
    refine ⟨z,ty _ (el.1.2 _ (low _ (d.domains.2 _ si₀).1)).1 _ zd,zr,?_⟩
    intro u b l ub ul
    obtain ⟨u₀,b₀,rfl,rfl,ub₀⟩ := actual_inclusion_graph_entry e ub
    rw [← map_at c.table ub₀,← map_at el.1 ul,e.mem]
    exact ev _ ((V.laws.power_spec _ _).mp (pair_domain c.table ub₀).1))
  have test s (si : V.mem s I) u (uk : V.sub u K) :
      V.mem s (V.app j u) ↔ M.mem (M.app U (e.j s)) (M.app p (e.j u)) := by
    have ux := low _ (rank_subset_mem w.v c.domain uk)
    have ab := (c.table.2 _ ((V.laws.power_spec _ _).mpr uk)).2
    have eq := (ur _ ((e.mem _ _).mpr si)).2 _ _ _ ((e.graph _ _ _).mpr ab) (el.1.2 _ ux).2
    rwa [e.mem,c.read₁ _ _ uk,and_iff_right si] at eq
  have atD s (si : V.mem s I) := (test s si _ (sub _ si)).mp (o.sections _ si).1
  have sec s (si : V.mem s I) u (ud : V.sub u (V.app D s)) :
      V.mem u (V.app F s) ↔ M.mem (M.app U (e.j s)) (M.app p (e.j u)) := by
    rw [(o.sections _ si).2 u,and_iff_right ud]
    exact test _ si _ (fun _ xu => sub _ si _ (ud _ xu))
  have kx := w.v.ordinals w.h.1.1 (at_top _ _) _ w.kδ
  have proj s t (si : V.mem s I) (ti : V.mem t I) (st : V.atPair O s t) :=
    actual_aligned_old_projection e w.h w.v d inc el tx ty kx si ti st read.labels
      (ur _ ((e.mem _ _).mpr si)).1 (ur _ ((e.mem _ _).mpr ti)).1 (atD _ si) (atD _ ti)
  obtain ⟨k,ke,ev⟩ := actual_aligned_old_values e w o c el tx ty inc um
    (fun _ si => ⟨atD _ si,sec _ si⟩) proj
  refine ⟨k,ke,?_⟩
  intro x xa
  have si := d.start
  obtain ⟨g,cg⟩ := intrinsic_seed_constant_map (D := V.app D V.empty) xa
  have dx := (d.domains.2 _ si).1
  have gx := low _ (rank_map_mem w.h w.v dx w.ax cg.1.map)
  have cg' : SeedConstant M (e.j (V.app D V.empty)) (e.j A) (e.j g) (e.j x) := by
    refine ⟨LevyGraph.of_map (lift_map e cg.1.map),?_⟩
    intro t td
    obtain ⟨u,ud,rfl⟩ := (e.members _ _).mp td
    exact (e.graph _ _ _).mpr (cg.2 _ ud)
  have cp := actual_selected_constant_image el tx ty (low _ dx) (low _ w.ax) gx
    ((e.mem _ _).mpr xa) cg'
  have gs := ((o.diagrams.rows _ si).2.stock _).mpr cg.1.map
  rw [o.constants _ si _ _ xa cg,← (c.scalar _ si _ gs).2,ev _ si _ gs,
    map_at cp.1.map (cp.2 _ (atD _ si))]

end IU13B2.Dyadic.InternalTree.Loom.RankSets
