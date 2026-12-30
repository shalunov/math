import RelayAlignedOldMapNative
import RelayAlignedOldLeastNative
import RelayAlignedOldTransposeNative
import RelayAlignedOldAcceptanceNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {V M : ZFCModel.{0}}

/-- The receiving model can supply a new embedding on the old rank.
The quotient and the functions used in Łoś are those of V throughout. -/
theorem actual_aligned_old_scalar
    {δ W A D S L q F : V.obj} {X Y p z : M.obj}
    (e : Inclusion V M) (h : Inaccessible V δ) (v : levels V δ W)
    (el : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (e.j (V.app W δ)) X) (ax : V.mem A (V.app W δ))
    (dx : V.mem D (V.app W δ)) (row : ExactSeedQuotient V D F A S L q)
    (zd : M.mem z (M.app p (e.j D)))
    (sec : ∀ a, V.sub a D → (V.mem a F ↔ M.mem z (M.app p (e.j a))))
    (a0 : ∃ a, V.mem a A) (sx : V.mem S (V.app W δ)) (uf : SeedUltra V D F) :
    ∃ k, Elementary M (e.j L) (M.app p (e.j A)) k ∧
      ∀ g, V.mem g S → M.app k (e.j (V.app q g)) = M.app (M.app p (e.j g)) z := by
  obtain ⟨k,km,ki,val⟩ := actual_aligned_old_map e h v el tx ty inc ax dx row zd sec
  refine ⟨k,⟨km,ki,?_⟩,val⟩
  intro n nw U T cu ct b b' pair t t' tu tv fit
  obtain ⟨n₀,nw₀,rfl⟩ := actual_inclusion_nat e nw
  obtain ⟨U₀,cu₀⟩ := V.map_space n₀ L
  obtain ⟨C,cc⟩ := V.map_space n₀ A
  have cu' := actual_inclusion_codes e nw₀ cu₀
  have cc' := actual_inclusion_codes e nw₀ cc
  have eq : U = e.j U₀ := M.laws.ext _ _ fun x => (cu x).trans (cu' x).symm
  subst U
  obtain ⟨a,la,la'⟩ := least_closed_factors cu cc' ct pair
  obtain ⟨ap,rfl⟩ := actual_aligned_old_least e h v el tx ty inc ax a0 nw₀ cc ct la'
  obtain ⟨G,g,reads⟩ := intrinsic_seed_los_all_relations uf a0 row.stock cc cu₀ row.map row.onto row.atomic
  obtain ⟨Grev,grev,swap⟩ := actual_closed_relation_swap g
  obtain ⟨b₀,a₀,rfl,rfl,ba⟩ :=
    actual_inclusion_graph_entry e (la _ (actual_inclusion_closed e cu₀ cc cu' cc' grev))
  have los : SeedLosPair V n₀ D F A L S C q a₀ b₀ := reads _ _ ((swap _ _).mp ba)
  obtain ⟨t₀,t₀u,rfl⟩ := (e.members _ _).mp tu
  have tm := (cu₀ _).mp t₀u
  obtain ⟨s,sm,st⟩ := intrinsic_seed_represent_target_tuple row.map row.onto tm
  have stock f (fs : V.mem f S) := (row.stock _).mp fs
  obtain ⟨R,rm,tr⟩ := intrinsic_seed_transpose_tuple sm stock cc
  obtain ⟨m,r⟩ := actual_aligned_old_transpose e h v el tx ty inc ax a0 nw₀ cc dx sx sm stock rm tr zd
  have tuple := M.map_ext ((ct _).mp tv) m (by
    intro i ii
    obtain ⟨i₀,ii₀,rfl⟩ := (e.members _ _).mp ii
    rw [fit _ ii,lift_app e tm ii₀,st _ ii₀,val _ (sm.2 _ ii₀).1,r _ ii₀])
  have nx := v.trans h.1.1 (at_top _ _) _ (rank_omega_mem h v) _ nw₀
  obtain ⟨P,prod⟩ := V.cartesian n₀ A
  have cx := rank_subset_mem v (rank_power_mem h v (limit_rank_product_object h v nx ax prod))
    (show V.sub C (V.power P) from fun f fc => (V.laws.power_spec _ _).mpr
      (fun w wf => (prod _).mpr ((LevyGraph.of_map ((cc _).mp fc)).1 _ wf)))
  have ar := rank_subset_mem v cx ((V.laws.power_spec _ _).mp ((e.mem _ _).mp ap))
  rw [e.mem,tuple]
  exact (los _ _ _ sm rm tm st tr).trans
    (actual_aligned_old_acceptance e h v el tx ty inc dx cx ar rm zd sec)

end IU13B2.Dyadic.InternalTree.Loom.RankSets
