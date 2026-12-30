import RelaySelectedShortSquaresNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- The truth set for any internal tuple relation is accepted precisely
when its image contains the tuple evaluated at the specified seed. -/
theorem actual_aligned_acceptance {δ W X Y j D F z R C a : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (M.app W δ) X) (dx : M.mem D (M.app W δ))
    (cx : M.mem C (M.app W δ)) (ax : M.mem a (M.app W δ))
    (rm : M.Map R D C) (zd : M.mem z (M.app j D)) (sec : SeedSection M j D z F) :
    SeedAccepted M D F (fun d => M.mem (M.app R d) a) ↔
      M.mem (M.app (M.app j R) z) (M.app j a) := by
  obtain ⟨U,test⟩ := seed_member_test (a := a) rm
  have sub : M.sub U D := fun _ du => ((test _).mp du).1
  have rx := inc _ (rank_map_mem h v dx cx rm)
  have ux := inc _ (rank_subset_mem v dx sub)
  have src : ∀ x, M.mem x U ↔ M.mem x D ∧ ∃ y, M.atPair R x y ∧ M.mem y a := fun x =>
    (test x).trans (and_congr_right fun xx => ⟨fun xa => ⟨_,(rm.2 _ xx).2,xa⟩,
      fun ⟨y,xy,ya⟩ => by change M.mem (M.app R x) a; rwa [map_at rm xy]⟩)
  have moved := original_copied_full_tuple_test el tx ty (inc _ dx) rx (inc _ ax) ux src
  have jm := elementary_literal_map_image el tx ty (inc _ dx) (inc _ cx) rx rm
  rw [seed_accepted_iff_of_test test,sec _,and_iff_right sub,moved _,and_iff_right zd]
  exact ⟨fun ⟨_,zy,ya⟩ => by rwa [map_at jm zy],fun za => ⟨_,(jm.2 _ zd).2,za⟩⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
