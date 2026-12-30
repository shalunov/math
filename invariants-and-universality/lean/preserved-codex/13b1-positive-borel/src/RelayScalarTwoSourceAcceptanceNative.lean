import RelayElementaryRankRelationImageNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 21000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

theorem actual_scalar_two_source_acceptance
    {κ η H J Y Y' p q D A F f C : M.obj}
    (h : Inaccessible M κ) (v : levels M κ H)
    (h' : Inaccessible M η) (v' : levels M η J)
    (pre : Elementary M (M.app H κ) (M.app J η) p)
    (issuer : Elementary M Y Y' q)
    (yt : M.isTrans Y)
    (dx : M.mem D (M.app H κ)) (dy : M.mem (M.power D) Y) (fy : M.mem F Y)
    (fr : M.mem f (M.app H κ)) (ar : M.mem A (M.app H κ))
    (cr : M.mem C (M.app H κ)) (fm : M.Map f D C)
    (agree : ∀ R, M.sub R D → M.app p R = M.app q R) :
    SeedAccepted M D F (fun d => M.mem (M.app f d) A) ↔
      SeedAccepted M (M.app p D) (M.app q F) (fun d => M.mem (M.app (M.app p f) d) (M.app p A)) := by
  obtain ⟨R,r⟩ := seed_member_test (a := A) fm
  have sub : M.sub R D := fun d dr => ((r _).mp dr).1
  have rx := rank_subset_mem v dx sub
  have ry := yt _ dy _ ((M.laws.power_spec _ _).mpr sub)
  have tx := v.trans h.1.1 (at_top _ _)
  have tx' := v'.trans h'.1.1 (at_top _ _)
  have src : ∀ x, M.mem x R ↔ M.mem x D ∧ ∃ a, M.atPair f x a ∧ M.mem a A := fun x =>
    (r x).trans (and_congr_right fun xx => ⟨fun h => ⟨_,(fm.2 _ xx).2,h⟩,
      fun ⟨a,xa,h⟩ => Eq.mp (congrArg (fun y => M.mem y A) (map_at fm xa).symm) h⟩)
  have kk := original_copied_full_tuple_test pre tx tx' dx fr ar rx src
  have pm := elementary_literal_map_image pre tx tx' dx cr fr fm
  have test : SeedTest M (M.app p D) (M.app p R)
      (fun x => M.mem (M.app (M.app p f) x) (M.app p A)) := fun x =>
    (kk x).trans (and_congr_right fun xx => ⟨fun ⟨a,xa,h⟩ => Eq.mp (congrArg (fun y => M.mem y (M.app p A)) (map_at pm xa).symm) h,
      fun h => ⟨_,(pm.2 _ xx).2,h⟩⟩)
  rw [seed_accepted_iff_of_test r,seed_accepted_iff_of_test test,agree _ sub]
  exact (issuer.mem_iff ry fy).symm

end IU13B2.Dyadic.InternalTree.Loom.RankSets
