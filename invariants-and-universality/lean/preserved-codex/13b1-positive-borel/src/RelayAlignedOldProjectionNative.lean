import RelayInclusionSeedGraphsNative
import RelayAlignedFactorNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets

/-- The included position map is fixed by the elementary embedding.
Matching old labels therefore give the same relabeled coordinate in
the image projection and in the seed at the smaller support. -/
theorem actual_aligned_old_projection {V M : ZFCModel.{0}}
    {δ W ℓ K I O N D P s t : V.obj} {X Y p r a b : M.obj}
    (e : Inclusion V M) (h : Inaccessible V δ) (v : levels V δ W)
    (c : SelectedCoordinates V ℓ K I O N D P (V.app W δ))
    (inc : M.sub (e.j (V.app W δ)) X) (el : Elementary M X Y p)
    (tx : M.isTrans X) (ty : M.isTrans Y) (kx : V.mem K (V.app W δ))
    (si : V.mem s I) (ti : V.mem t I) (st : V.atPair O s t)
    (rm : M.Map r (e.j ℓ) Y) (sa : SeedPullFunc M (e.j s) r a)
    (tb : SeedPullFunc M (e.j t) r b)
    (sj : M.mem a (M.app p (e.j (V.app D s))))
    (tj : M.mem b (M.app p (e.j (V.app D t)))) :
    M.app (M.app p (e.j (V.app P (V.ordered s t)))) b = a := by
  obtain ⟨u,um,pos,pm,proj⟩ := c.read _ _ si ti st
  have old {z : V.obj} (zr : V.mem z (V.app W δ)) : M.mem (e.j z) X :=
    inc _ ((e.mem _ _).mpr zr)
  have wx := rank_omega_mem h v
  have wx' : M.mem M.omega X := e.natural ▸ old wx
  have fix := (actual_selected_omega_fixed el tx ty wx').2
  have nat i (ii : V.mem i I) := v.trans h.1.1 (at_top _ _) _ wx _ (c.lengths.2 _ ii).1
  have nw i (ii : V.mem i I) : M.mem (e.j (V.app N i)) M.omega :=
    e.natural ▸ (e.mem _ _).mpr (c.lengths.2 _ ii).1
  have ux := old (rank_map_mem h v (nat _ si) (nat _ ti) um)
  have px := old (c.projections.2 _ st).1
  have fixed := elementary_fixes_internal_index_map el tx ty (old (nat _ si)) (old (nat _ ti))
    ux (nw _ si) (nw _ ti) fix (lift_map e um)
  have included : SeedPositionProjection M (e.j u) (e.j (V.app P (V.ordered s t))) := by
    intro x y xy
    obtain ⟨f,g,rfl,rfl,fg⟩ := actual_inclusion_graph_entry e xy
    exact (actual_inclusion_seed_pull_iff e).mpr (proj _ _ fg)
  have moved := elementary_image_seed_projection el tx ty ux px included
  rw [fixed] at moved
  have dx := old (c.domains.2 _ si).1
  have image := elementary_literal_map_image el tx ty (old (c.domains.2 _ ti).1) dx px
    (lift_map e pm)
  have entry := image.2 _ tj
  have stock := actual_inclusion_codes e (c.lengths.2 _ si).1 (c.stock _ si)
  have maps z (zj : M.mem z (M.app p (e.j (V.app D s)))) :
      M.Map z (e.j (V.app N s)) (M.app p (e.j K)) := by
    have m := (elementary_full_function_space el tx ty (old (nat _ si)) (old kx) dx
      stock _ (ty _ (el.1.2 _ dx).1 _ zj)).mp zj
    rwa [fix _ (nw _ si)] at m
  have wm := maps _ entry.1
  have am := maps _ sj
  apply M.map_ext wm am
  intro i ii
  obtain ⟨k,kn,rfl⟩ := (e.members _ _).mp ii
  have ku := (um.2 _ kn).2
  obtain ⟨z,sz,tz⟩ := (pos _ _).mp ku
  have zr := (rm.2 _ ((e.mem _ _).mpr (pair_domain (c.labels _ si) sz).2)).2
  have az := (sa _ _).mpr ⟨_,(e.graph _ _ _).mpr sz,zr⟩
  have bz := (tb _ _).mpr ⟨_,(e.graph _ _ _).mpr tz,zr⟩
  have wz := (moved _ _ entry.2 _ _).mpr ⟨_,(e.graph _ _ _).mpr ku,bz⟩
  exact (map_at wm wz).trans (map_at am az).symm

end IU13B2.Dyadic.InternalTree.Loom.RankSets
