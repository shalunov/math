import RelaySeedFactorMapNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem intrinsic_seed_factor_elementary {D D' F F' A H H' T T' q q' p : M.obj}
    (I : ExactSeedQuotient M D F A H T q) (I' : ExactSeedQuotient M D' F' A H' T' q')
    (uf : SeedUltra M D F) (uf' : SeedUltra M D' F')
    (a0 : ∃ a, M.mem a A) (pm : M.Map p D' D) (pull : SeedPullMeasure M D D' F F' p) :
    ∃ k, Elementary M T T' k ∧
      ∀ f g, M.mem f H → M.mem g H' → SeedPullFunc M p f g →
        M.app k (M.app q f) = M.app q' g := by
  obtain ⟨k,km,ki,kr⟩ := intrinsic_seed_factor_map I I' pm pull
  refine ⟨k,⟨km,ki,?_⟩,kr⟩
  intro n nw Y Y' ct ct' b b' pair t t' tt tt' matcht
  have tm := (ct _).mp tt
  have tm' := (ct' _).mp tt'
  obtain ⟨X,ca⟩ := M.map_space n A
  obtain ⟨a,la,la'⟩ := least_closed_factors ct ca ct' pair
  obtain ⟨G,g,reads⟩ := intrinsic_seed_los_all_relations uf a0 I.stock ca ct I.map I.onto I.atomic
  obtain ⟨Grev,grev,swap⟩ := actual_closed_relation_swap g
  have los : SeedLosPair M n D F A T H X q a b := reads _ _ ((swap _ _).mp (la _ grev))
  obtain ⟨G',g',reads'⟩ := intrinsic_seed_los_all_relations uf' a0 I'.stock ca ct' I'.map I'.onto I'.atomic
  have los' : SeedLosPair M n D' F' A T' H' X q' a b' := reads' _ _ (la' _ g')
  obtain ⟨s,sm,st⟩ := intrinsic_seed_represent_target_tuple I.map I.onto tm
  obtain ⟨s',sm',sp⟩ := actual_seed_pull_tuple pm sm (fun f fh => (I.stock _).mp fh) I'.stock
  have st' i (ii : M.mem i n) : M.app t' i = M.app q' (M.app s' i) := by
    rw [matcht _ ii,st _ ii,kr _ _ (sm.2 _ ii).1 (sm'.2 _ ii).1 (sp _ ii)]
  obtain ⟨W,wm,w⟩ := intrinsic_seed_transpose_tuple sm (fun f h => (I.stock _).mp h) ca
  obtain ⟨W',wm',w'⟩ := intrinsic_seed_transpose_tuple sm' (fun f h => (I'.stock _).mp h) ca
  have align := seed_pulled_tuple_transpose pm sm sm' wm wm' ca
    (fun f h => (I.stock _).mp h) (fun f h => (I'.stock _).mp h) sp w w'
  obtain ⟨B,test⟩ := seed_member_test (a := a) wm
  have transport : SeedAccepted M D F (fun d => M.mem (M.app W d) a) ↔
      SeedAccepted M D' F' (fun d => M.mem (M.app W' d) a) :=
    (intrinsic_seed_acceptance_pull pm pull test).trans
      (seed_accepted_congr (fun d dd => by rw [align _ dd]))
  exact (los _ _ _ sm wm tm st w).trans
    (transport.trans (los' _ _ _ sm' wm' tm' st' w').symm)

end IU13B2.Dyadic.InternalTree.Loom
