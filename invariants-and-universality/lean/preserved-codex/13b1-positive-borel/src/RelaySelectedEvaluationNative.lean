import RelaySelectedStrengthSeedsNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Evaluation at the issuer's seed descends to an atomic map on the exact quotient. -/
theorem actual_selected_evaluation {X Y j D F A S T q s : M.obj}
    (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (pd : M.mem (M.power D) X) (ax : M.mem A X) (sx : M.mem S X)
    (sj : M.mem s (M.app j D)) (sec : SeedSection M j D s F)
    (chart : ExactSeedQuotient M D F A S T q) :
    ∃ b, AttemptAtomic M b T (M.app j A) ∧
      ∀ f, M.mem f S → M.app b (M.app q f) = M.app (M.app j f) s := by
  have dx : M.mem D X := tx _ pd _ ((M.laws.power_spec _ _).mpr (fun _ h => h))
  have stock f (fs : M.mem f S) : M.mem f X ∧ M.Map f D A :=
    ⟨tx _ sx _ fs,(chart.stock _).mp fs⟩
  obtain ⟨a,am,eval⟩ := seed_factor_table el tx ty dx ax stock sj
  have atom f g (c : Bool) (fs : M.mem f S) (gs : M.mem g S) :
      testAt M c (M.app q f) (M.app q g) ↔ testAt M c (M.app a f) (M.app a g) := by
    obtain ⟨C,test,truth⟩ := factor_truth_seed el tx ty pd ax (stock _ fs).1 (stock _ gs).1
      (stock _ fs).2 (stock _ gs).2 sj sec (eval _ fs) (eval _ gs) c
    have ct : SeedTest M D C (fun d => testAt M c (M.app f d) (M.app g d)) := test
    exact (chart.atomic _ _ c fs gs).trans ((seed_accepted_iff_of_test (F := F) ct).trans truth)
  obtain ⟨b,r⟩ := M.relate T (M.app j A) (push q (M.env a))
    (fun z => ∃ f, M.atPair (z 2) f (z 0) ∧ M.atPair (z 3) f (z 1)) (by sets16410)
  change M.Rel T (M.app j A) b (fun x y => ∃ f, M.atPair q f x ∧ M.atPair a f y) at r
  obtain ⟨bm,_⟩ := r.map (by
    intro x xt
    obtain ⟨f,fs,rfl⟩ := chart.onto _ xt
    refine ⟨_,(am.2 _ fs).1,⟨f,(chart.map.2 _ fs).2,(am.2 _ fs).2⟩,?_⟩
    rintro y _ ⟨g,qg,ag⟩
    exact (map_at am ag).symm.trans
      ((atom g f true (pair_domain chart.map qg).1 fs).mp (map_at chart.map qg)))
  have read f (fs : M.mem f S) : M.app b (M.app q f) = M.app a f :=
    map_at bm ((r.2 _ _ (chart.map.2 _ fs).1 (am.2 _ fs).1).mpr
      ⟨f,(chart.map.2 _ fs).2,(am.2 _ fs).2⟩)
  refine ⟨b,⟨LevyGraph.of_map bm,?_⟩,?_⟩
  · intro x y u v xu yv
    obtain ⟨f,fs,rfl⟩ := chart.onto _ (pair_domain bm xu).1
    obtain ⟨g,gs,rfl⟩ := chart.onto _ (pair_domain bm yv).1
    rw [← map_at bm xu,← map_at bm yv,read _ fs,read _ gs]
    exact ⟨atom _ _ true fs gs,atom _ _ false fs gs⟩
  · intro f fs
    have fm := elementary_literal_map_image el tx ty dx ax (stock _ fs).1 (stock _ fs).2
    exact (read _ fs).trans (map_at fm (eval _ fs)).symm

end IU13B2.Dyadic.InternalTree.Loom.RankSets
