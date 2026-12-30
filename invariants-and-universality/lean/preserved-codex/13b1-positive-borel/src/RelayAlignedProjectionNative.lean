import RelaySelectedShortSquaresNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- The image projection respects a common relabeling of the two seeds.
Only the values of the relabeling on the displayed coordinates are used. -/
theorem actual_aligned_projection {δ W ℓ K I O N D P X Y j s t w : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (c : SelectedCoordinates M ℓ K I O N D P (M.app W δ))
    (inc : M.sub (M.app W δ) X) (el : Elementary M X Y j)
    (tx : M.isTrans X) (ty : M.isTrans Y) (kx : M.mem K X)
    (fix : ∀ i, M.mem i M.omega → M.app j i = i)
    (si : M.mem s I) (ti : M.mem t I) (st : M.atPair O s t)
    {R a b : M.obj}
    (sa : ∀ i, M.mem i (M.app N s) → M.app a i = M.app R (M.app s i))
    (tb : ∀ i, M.mem i (M.app N t) → M.app b i = M.app R (M.app t i))
    (sj : M.mem a (M.app j (M.app D s))) (tj : M.mem b (M.app j (M.app D t)))
    (wj : M.mem w (M.app j (M.app D s)))
    (tw : M.atPair (M.app j (M.app P (M.ordered s t))) b w) : w = a := by
  obtain ⟨r,rm,pos,_,proj⟩ := c.read _ _ si ti st
  have nat i (ii : M.mem i I) := (v.trans h.1.1 (at_top _ _)) _
    (rank_omega_mem h v) _ (c.lengths.2 _ ii).1
  have rx := inc _ (rank_map_mem h v (nat _ si) (nat _ ti) rm)
  have fixed := elementary_fixes_internal_index_map el tx ty (inc _ (nat _ si)) (inc _ (nat _ ti))
    rx (c.lengths.2 _ si).1 (c.lengths.2 _ ti).1 fix rm
  have moved := elementary_image_seed_projection el tx ty rx (inc _ (c.projections.2 _ st).1) proj
  rw [fixed] at moved
  have maps i (ii : M.mem i I) z (zj : M.mem z (M.app j (M.app D i))) :
      M.Map z (M.app N i) (M.app j K) := by
    have dx := inc _ (c.domains.2 _ ii).1
    have m := (elementary_full_function_space el tx ty (inc _ (nat _ ii)) kx dx
      (c.stock _ ii) _ (ty _ (el.1.2 _ dx).1 _ zj)).mp zj
    rwa [fix _ (c.lengths.2 _ ii).1] at m
  apply M.map_ext (maps _ si _ wj) (maps _ si _ sj)
  intro i ii
  rw [seed_pull_function_read rm (maps _ ti _ tj) (maps _ si _ wj) (moved _ _ tw) ii,
    tb _ (rm.2 _ ii).1,seed_position_reads (c.labels _ si) (c.labels _ ti) rm pos _ ii,sa _ ii]

end IU13B2.Dyadic.InternalTree.Loom.RankSets
