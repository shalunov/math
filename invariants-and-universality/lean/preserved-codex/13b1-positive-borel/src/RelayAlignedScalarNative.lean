import RelayAlignedAcceptanceNative
import RelayAlignedLeastNative
import RelayAlignedTransposeNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Evaluate the actual scalar quotient into the whole image p(A).
Internal Łoś and coordinate replacement give elementarity for every
arity in the model, including externally nonstandard ones. -/
theorem actual_aligned_scalar {δ W X Y p A D S L q F z : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (el : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (M.app W δ) X) (ax : M.mem A (M.app W δ)) (a0 : ∃ a, M.mem a A)
    (dx : M.mem D (M.app W δ)) (sx : M.mem S (M.app W δ))
    (zd : M.mem z (M.app p D)) (sec : SeedSection M p D z F)
    (uf : SeedUltra M D F) (row : ExactSeedQuotient M D F A S L q) :
    ∃ k, Elementary M L (M.app p A) k ∧
      ∀ g, M.mem g S → M.app k (M.app q g) = M.app (M.app p g) z := by
  obtain ⟨k,atom,read⟩ := actual_selected_evaluation el tx ty (inc _ (rank_power_mem h v dx))
    (inc _ ax) (inc _ sx) zd sec row
  have km := atom.1.map
  refine ⟨k,⟨km,fun _ _ xl yl => (atom.2 _ _ _ _ (km.2 _ xl).2 (km.2 _ yl).2).1.mpr,?_⟩,read⟩
  intro n nw U V cu cv b b' pair t t' tu tv matcht
  have tm := (cu _).mp tu
  have tm' := (cv _).mp tv
  obtain ⟨C,cc⟩ := M.map_space n A
  obtain ⟨a,la,la'⟩ := least_closed_factors cu cc cv pair
  obtain ⟨ar,rfl⟩ := actual_aligned_least h v el tx ty inc ax a0 nw cc cv la'
  obtain ⟨G,g,reads⟩ := intrinsic_seed_los_all_relations uf a0 row.stock cc cu row.map row.onto row.atomic
  obtain ⟨Grev,grev,swap⟩ := actual_closed_relation_swap g
  have los : SeedLosPair M n D F A L S C q a b := reads _ _ ((swap _ _).mp (la _ grev))
  obtain ⟨s,sm,st⟩ := intrinsic_seed_represent_target_tuple row.map row.onto tm
  have stock f (fs : M.mem f S) := (row.stock _).mp fs
  obtain ⟨R,rm,tr⟩ := intrinsic_seed_transpose_tuple sm stock cc
  obtain ⟨m,r⟩ := actual_aligned_transpose h v el tx ty inc ax a0 nw cc dx sx sm stock rm tr zd
  have eq := M.map_ext tm' m (by
    intro i ii
    rw [matcht _ ii,st _ ii,read _ (sm.2 _ ii).1,r _ ii])
  have nx := v.trans h.1.1 (at_top _ _) _ (rank_omega_mem h v) _ nw
  obtain ⟨P,prod⟩ := M.cartesian n A
  have cx := rank_subset_mem v (rank_power_mem h v (limit_rank_product_object h v nx ax prod))
    (show M.sub C (M.power P) from fun f fc => (M.laws.power_spec _ _).mpr
      (fun w wf => (prod _).mpr ((LevyGraph.of_map ((cc _).mp fc)).1 _ wf)))
  rw [eq]
  exact (los _ _ _ sm rm tm st tr).trans (actual_aligned_acceptance h v el tx ty inc dx cx ar rm zd sec)

end IU13B2.Dyadic.InternalTree.Loom.RankSets
