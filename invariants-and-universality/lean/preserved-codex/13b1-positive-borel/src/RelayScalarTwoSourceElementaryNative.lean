import RelayScalarTwoSourceTransposeNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

theorem original_scalar_two_source_elementary_copy
    {κ η H J Y Y' p q D A F S T T' f f' k : M.obj}
    (h : Inaccessible M κ) (v : levels M κ H)
    (h' : Inaccessible M η) (v' : levels M η J)
    (pre : Elementary M (M.app H κ) (M.app J η) p)
    (issuer : Elementary M Y Y' q) (yt : M.isTrans Y)
    (fix : ∀ n, M.mem n M.omega → M.app p n = n)
    (dx : M.mem D (M.app H κ)) (ax : M.mem A (M.app H κ)) (sx : M.mem S (M.app H κ))
    (dy : M.mem (M.power D) Y) (fy : M.mem F Y)
    (agree : ∀ R, M.sub R D → M.app p R = M.app q R)
    (I : ExactSeedQuotient M D F A S T f)
    (I' : ExactSeedQuotient M (M.app p D) (M.app q F) (M.app p A) (M.app p S) T' f')
    (uf : SeedUltra M D F) (uf' : SeedUltra M (M.app p D) (M.app q F))
    (a0 : ∃ a, M.mem a A) (km : M.Map k T T') (ki : M.InjOn k T)
    (read : ∀ g, M.mem g S → M.app k (M.app f g) = M.app f' (M.app p g)) :
    Elementary M T T' k := by
  have tx := v.trans h.1.1 (at_top _ _)
  have tx' := v'.trans h'.1.1 (at_top _ _)
  obtain ⟨a,aa⟩ := a0
  have a0' : ∃ a, M.mem a (M.app p A) := ⟨_,(pre.mem_iff (tx _ ax _ aa) ax).mpr aa⟩
  refine ⟨km,ki,?_⟩
  intro n nw U U' cu cu' a a' least t t' tt tt' matcht
  obtain ⟨C,cc⟩ := M.map_space n A
  have nX := tx _ (rank_omega_mem h v) _ nw
  have nX' := tx' _ (rank_omega_mem h' v') _ nw
  obtain ⟨P,cp⟩ := M.cartesian n A
  have cx := rank_subset_mem v (rank_power_mem h v (limit_rank_product_object h v nX ax cp))
    (show M.sub C (M.power P) from fun z zz => (M.laws.power_spec _ _).mpr (fun d dd =>
      (cp _).mpr ((LevyGraph.of_map ((cc _).mp zz)).1 _ dd)))
  have cc' : codes M n (M.app p A) (M.app p C) := by
    intro x
    constructor
    · intro xc
      have x' := tx' _ (pre.1.2 _ cx).1 _ xc
      have out := (elementary_full_function_space pre tx tx' nX ax cx cc _ x').mp xc
      rwa [fix _ nw] at out
    · intro xm
      have xr := rank_map_mem h' v' nX' (pre.1.2 _ ax).1 xm
      apply (elementary_full_function_space pre tx tx' nX ax cx cc _ xr).mpr
      rwa [fix _ nw]
  obtain ⟨b,ab,ba'⟩ := least_closed_factors cu cc cu' least
  obtain ⟨b',atomPair,bb'⟩ := least_closed_factors cc cc' cu' ba'
  obtain ⟨bx,rfl⟩ := elementary_rank_image_least_relation h v h' v' pre ax fix nw cc cc' atomPair
  obtain ⟨G,g,ev⟩ := intrinsic_seed_los_all_relations uf ⟨_,aa⟩ I.stock cc cu I.map I.onto I.atomic
  obtain ⟨R,rg,swap⟩ := actual_closed_relation_swap g
  have los := ev _ _ ((swap _ _).mp (ab _ rg))
  obtain ⟨G',g',ev'⟩ := intrinsic_seed_los_all_relations uf' a0' I'.stock cc' cu' I'.map I'.onto I'.atomic
  have los' := ev' _ _ (bb' _ g')
  have tm := (cu _).mp tt
  have tm' := (cu' _).mp tt'
  obtain ⟨s,sm,st⟩ := intrinsic_seed_represent_target_tuple I.map I.onto tm
  obtain ⟨W,wm,w⟩ := intrinsic_seed_transpose_tuple sm (fun f h => (I.stock _).mp h) cc
  have sr := rank_map_mem h v nX sx sm
  have wr := rank_map_mem h v dx cx wm
  have sm' := elementary_literal_map_image pre tx tx' nX sx sr sm
  rw [fix _ nw] at sm'
  have wm' := elementary_literal_map_image pre tx tx' dx cx wr wm
  have wt d u (du : M.atPair W d u) : SeedTupleRead M s d u := by
    rw [← map_at wm du]
    exact w _ (pair_domain wm du).1
  have wt' d (dd : M.mem d (M.app p D)) :
      SeedTupleRead M (M.app p s) d (M.app (M.app p W) d) :=
    original_elementary_transposes_actual_seed_tuple pre tx tx' sr wr wt _ _ (wm'.2 _ dd).2
  have st' i (ii : M.mem i n) :
      M.app t' i = M.app f' (M.app (M.app p s) i) := by
    have iw := M.omega_ord.1 _ nw _ ii
    have ix := tx _ nX _ ii
    have vi := tx _ sx _ (sm.2 _ ii).1
    have mv := elementary_atPair_image pre tx tx' sr ix vi (sm.2 _ ii).2
    rw [fix _ iw] at mv
    rw [matcht _ ii,st _ ii,read _ (sm.2 _ ii).1,map_at sm' mv]
  have tp := actual_scalar_two_source_acceptance h v h' v' pre issuer yt dx dy fy wr bx cx wm agree
  exact (los _ _ _ sm wm tm st w).trans
    (tp.trans (los' _ _ _ sm' wm' tm' st' wt').symm)

end IU13B2.Dyadic.InternalTree.Loom.RankSets
