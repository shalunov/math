import RelayAlignedOldTupleNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {V M : ZFCModel.{0}}

private theorem aligned_old_tuple_read {s d u : V.obj} (e : Inclusion V M)
    (read : SeedTupleRead V s d u) : SeedTupleRead M (e.j s) (e.j d) (e.j u) := by
  intro i x
  constructor
  · intro ix
    obtain ⟨k,a,rfl,rfl,ka⟩ := actual_inclusion_graph_entry e ix
    obtain ⟨f,kf,da⟩ := (read _ _).mp ka
    exact ⟨e.j f,(e.graph _ _ _).mpr kf,(e.graph _ _ _).mpr da⟩
  · rintro ⟨f,if',dx⟩
    obtain ⟨k,g,rfl,rfl,kg⟩ := actual_inclusion_graph_entry e if'
    obtain ⟨b,a,eq,rfl,ba⟩ := actual_inclusion_graph_entry e dx
    obtain rfl := e.inj _ _ eq
    exact (e.graph _ _ _).mpr ((read _ _).mpr ⟨_,kg,ba⟩)

/-- Transfer the transpose of the original representatives, then evaluate
each coordinate in the receiving model at its chosen seed. -/
theorem actual_aligned_old_transpose {δ W A n C D S s R : V.obj} {X Y p z : M.obj}
    (e : Inclusion V M) (h : Inaccessible V δ) (v : levels V δ W)
    (el : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (e.j (V.app W δ)) X) (ax : V.mem A (V.app W δ))
    (a0 : ∃ a, V.mem a A) (nw : V.mem n V.omega) (cc : codes V n A C)
    (dx : V.mem D (V.app W δ)) (sx : V.mem S (V.app W δ))
    (sm : V.Map s n S) (stock : ∀ g, V.mem g S → V.Map g D A)
    (rm : V.Map R D C) (tr : ∀ d, V.mem d D → SeedTupleRead V s d (V.app R d))
    (zd : M.mem z (M.app p (e.j D))) :
    M.Map (M.app (M.app p (e.j R)) z) (e.j n) (M.app p (e.j A)) ∧
      ∀ i, V.mem i n → M.app (M.app (M.app p (e.j R)) z) (e.j i) =
        M.app (M.app p (e.j (V.app s i))) z := by
  have old {a : V.obj} (ar : V.mem a (V.app W δ)) : M.mem (e.j a) X :=
    inc _ ((e.mem _ _).mpr ar)
  have tw := v.trans h.1.1 (at_top _ _)
  have wx := rank_omega_mem h v
  have nx := tw _ wx _ nw
  have wx' : M.mem M.omega X := e.natural ▸ old wx
  have fix := (actual_selected_omega_fixed el tx ty wx').2
  obtain ⟨P,prod⟩ := V.cartesian n A
  have cx := rank_subset_mem v (rank_power_mem h v (limit_rank_product_object h v nx ax prod))
    (show V.sub C (V.power P) from fun f fc => (V.laws.power_spec _ _).mpr
      (fun w wf => (prod _).mpr ((LevyGraph.of_map ((cc _).mp fc)).1 _ wf)))
  have sr := old (rank_map_mem h v nx sx sm)
  have rr := old (rank_map_mem h v dx cx rm)
  have rj := elementary_literal_map_image el tx ty (old dx) (old cx) rr (lift_map e rm)
  have cj := actual_aligned_old_tuple e h v el tx ty inc ax a0 nw cc
  have zm := (cj _).mp (rj.2 _ zd).1
  have read d u (du : M.atPair (e.j R) d u) : SeedTupleRead M (e.j s) d u := by
    obtain ⟨b,a,rfl,rfl,ba⟩ := actual_inclusion_graph_entry e du
    rw [← map_at rm ba]
    exact aligned_old_tuple_read e (tr _ (pair_domain rm ba).1)
  have moved := original_elementary_transposes_actual_seed_tuple el tx ty sr rr read _ _
    (rj.2 _ zd).2
  refine ⟨zm,?_⟩
  intro i ii
  have iw : M.mem (e.j i) M.omega := e.natural ▸ (e.mem _ _).mpr (V.omega_ord.1 _ nw _ ii)
  have ix := old (tw _ nx _ ii)
  have gx := old (tw _ sx _ (sm.2 _ ii).1)
  have ig := elementary_atPair_image el tx ty sr ix gx ((e.graph _ _ _).mpr (sm.2 _ ii).2)
  rw [fix _ iw] at ig
  have gm := elementary_literal_map_image el tx ty (old dx) (old ax) gx
    (lift_map e (stock _ (sm.2 _ ii).1))
  exact map_at zm ((moved _ _).mpr ⟨_,ig,(gm.2 _ zd).2⟩)

end IU13B2.Dyadic.InternalTree.Loom.RankSets
