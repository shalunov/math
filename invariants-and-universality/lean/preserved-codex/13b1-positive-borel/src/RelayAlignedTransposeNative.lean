import RelayAlignedTupleStockNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Transpose a tuple of representatives before evaluating at a seed.
Each coordinate of the image tuple evaluates the original representative
at that coordinate, for every internal finite arity. -/
theorem actual_aligned_transpose {δ W X Y j A n C D S s R z : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (M.app W δ) X) (ax : M.mem A (M.app W δ)) (a0 : ∃ a, M.mem a A)
    (nw : M.mem n M.omega) (cc : codes M n A C)
    (dx : M.mem D (M.app W δ)) (sx : M.mem S (M.app W δ))
    (sm : M.Map s n S) (stock : ∀ g, M.mem g S → M.Map g D A)
    (rm : M.Map R D C) (tr : ∀ d, M.mem d D → SeedTupleRead M s d (M.app R d))
    (zd : M.mem z (M.app j D)) :
    M.Map (M.app (M.app j R) z) n (M.app j A) ∧
      ∀ i, M.mem i n → M.app (M.app (M.app j R) z) i = M.app (M.app j (M.app s i)) z := by
  have tw := v.trans h.1.1 (at_top _ _)
  have nx := tw _ (rank_omega_mem h v) _ nw
  have fix := (actual_selected_omega_fixed el tx ty (inc _ (rank_omega_mem h v))).2
  obtain ⟨P,prod⟩ := M.cartesian n A
  have cx := rank_subset_mem v (rank_power_mem h v (limit_rank_product_object h v nx ax prod))
    (show M.sub C (M.power P) from fun f fc => (M.laws.power_spec _ _).mpr
      (fun w wf => (prod _).mpr ((LevyGraph.of_map ((cc _).mp fc)).1 _ wf)))
  have sr := inc _ (rank_map_mem h v nx sx sm)
  have rr := inc _ (rank_map_mem h v dx cx rm)
  have rj := elementary_literal_map_image el tx ty (inc _ dx) (inc _ cx) rr rm
  have cj := actual_aligned_tuple_stock h v el tx ty inc ax a0 nw cc
  have zm := (cj _).mp (rj.2 _ zd).1
  have read d u (du : M.atPair R d u) : SeedTupleRead M s d u := by
    rw [← map_at rm du]
    exact tr _ (pair_domain rm du).1
  have moved := original_elementary_transposes_actual_seed_tuple el tx ty sr rr read _ _
    (rj.2 _ zd).2
  refine ⟨zm,?_⟩
  intro i ii
  have ix := inc _ (tw _ nx _ ii)
  have gx := inc _ (tw _ sx _ (sm.2 _ ii).1)
  have ig := elementary_atPair_image el tx ty sr ix gx (sm.2 _ ii).2
  rw [fix _ (M.omega_ord.1 _ nw _ ii)] at ig
  have gm := elementary_literal_map_image el tx ty (inc _ dx) (inc _ ax) gx
    (stock _ (sm.2 _ ii).1)
  exact map_at zm ((moved _ _).mpr ⟨_,ig,(gm.2 _ zd).2⟩)

end IU13B2.Dyadic.InternalTree.Loom.RankSets
