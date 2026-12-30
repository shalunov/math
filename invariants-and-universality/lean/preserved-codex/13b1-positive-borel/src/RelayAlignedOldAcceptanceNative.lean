import RelayAlignedFactorNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets

/-- Take the membership test in the old model first. Its image tests
the supplied new seed using only the section equation for old subsets. -/
theorem actual_aligned_old_acceptance {V M : ZFCModel.{0}}
    {δ W D F R C a : V.obj} {X Y p z : M.obj}
    (e : Inclusion V M) (h : Inaccessible V δ) (v : levels V δ W)
    (el : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (e.j (V.app W δ)) X)
    (dx : V.mem D (V.app W δ)) (cx : V.mem C (V.app W δ))
    (ax : V.mem a (V.app W δ)) (rm : V.Map R D C)
    (zd : M.mem z (M.app p (e.j D)))
    (sec : ∀ B, V.sub B D → (V.mem B F ↔ M.mem z (M.app p (e.j B)))) :
    SeedAccepted V D F (fun d => V.mem (V.app R d) a) ↔
      M.mem (M.app (M.app p (e.j R)) z) (M.app p (e.j a)) := by
  obtain ⟨U,test⟩ := seed_member_test (a := a) rm
  have sub : V.sub U D := fun _ du => ((test _).mp du).1
  have old {x : V.obj} (hx : V.mem x (V.app W δ)) : M.mem (e.j x) X :=
    inc _ ((e.mem _ _).mpr hx)
  have rx := old (rank_map_mem h v dx cx rm)
  have ux := old (rank_subset_mem v dx sub)
  have lm := lift_map e rm
  have src : ∀ x, M.mem x (e.j U) ↔ M.mem x (e.j D) ∧
      ∃ y, M.atPair (e.j R) x y ∧ M.mem y (e.j a) := by
    intro x
    constructor
    · intro xu
      obtain ⟨d,du,rfl⟩ := (e.members _ _).mp xu
      obtain ⟨dd,da⟩ := (test _).mp du
      exact ⟨(e.mem _ _).mpr dd,_,(e.graph _ _ _).mpr (rm.2 _ dd).2,(e.mem _ _).mpr da⟩
    · rintro ⟨xd,y,xy,ya⟩
      obtain ⟨d,dd,rfl⟩ := (e.members _ _).mp xd
      rw [← map_at lm xy,lift_app e rm dd] at ya
      exact (e.mem _ _).mpr ((test _).mpr ⟨dd,(e.mem _ _).mp ya⟩)
  have moved := original_copied_full_tuple_test el tx ty (old dx) rx (old ax) ux src
  have pm := elementary_literal_map_image el tx ty (old dx) (old cx) rx lm
  rw [seed_accepted_iff_of_test test,sec _ sub,moved _,and_iff_right zd]
  exact ⟨fun ⟨_,zy,ya⟩ => by rwa [map_at pm zy],fun za => ⟨_,(pm.2 _ zd).2,za⟩⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
