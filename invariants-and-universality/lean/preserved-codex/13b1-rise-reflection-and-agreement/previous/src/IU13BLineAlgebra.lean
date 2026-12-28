import IU13BLineCuts
import RealCompleteness1796

namespace IU13B.ModelBT.Line.Cuts
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {L : Line M} {P S f m W F x y z : M.obj}
set_option maxHeartbeats 2000000

open IU16410.SINMetric IU16411 IU1796.Ground IU1796.History

variable {O I G : M.obj}
theorem cancel (r : FieldLaws M S f m O I) (hx : M.mem x S) (hy : M.mem y S)
    (hz : M.mem z S) (e : joinVal M f x z = joinVal M f y z) : x = y := by
  obtain ⟨w,hw,t⟩ := r.negate _ hz
  have v := congrArg (fun u => joinVal M f u w) e
  change joinVal M f (joinVal M f x z) w = joinVal M f (joinVal M f y z) w at v
  rwa [r.addAssoc _ _ _ hx hz hw,r.addAssoc _ _ _ hy hz hw,t,r.addZero _ hx,r.addZero _ hy] at v

theorem vanish (r : FieldLaws M S f m O I) (hx : M.mem x S) : joinVal M m x O = O := by
  have h := r.product.closed hx r.zero
  have a := r.distrib _ _ _ hx r.zero r.zero
  rw [r.addZero _ r.zero] at a
  apply cancel r h r.zero h
  rw [←a,r.addComm _ _ r.zero h,r.addZero _ h]

theorem product_ne (r : FieldLaws M S f m O I)
    (hx : M.mem x S) (hy : M.mem y S) (nx : O ≠ x) (ny : O ≠ y) :
    O ≠ joinVal M m x y := by
  intro e
  obtain ⟨v,hv,t⟩ := r.invert _ hy ny.symm
  apply nx
  have u := r.mulAssoc _ _ _ hx hy hv
  rwa [←e,r.mulComm _ _ r.zero hv,vanish r hv,t,r.mulOne _ hx] at u

theorem strict_iff (c : OrderedLaws M S f m W O) (j : StrictPart M S W G)
    (hx : M.mem x S) (hy : M.mem y S) :
    (x = y ∨ M.atPair G x y) ↔ M.atPair W x y := by
  rw [j.2 _ _ hx hy]
  constructor
  · rintro (rfl|t)
    · exact (c.total _ _ hx hx).elim id id
    exact t.1
  intro e
  by_cases k : x = y
  · exact .inl k
  exact .inr ⟨e,k⟩

theorem strict_total (c : OrderedLaws M S f m W O) (j : StrictPart M S W G)
    (hx : M.mem x S) (hy : M.mem y S) :
    x = y ∨ M.atPair G x y ∨ M.atPair G y x := by
  by_cases k : x = y
  · exact .inl k
  exact .inr ((c.total _ _ hx hy).imp (fun h => (j.2 _ _ hx hy).mpr ⟨h,k⟩)
    (fun h => (j.2 _ _ hy hx).mpr ⟨h,fun e => k e.symm⟩))

theorem strict_trans (c : OrderedLaws M S f m W O) (j : StrictPart M S W G)
    (hx : M.mem x S) (hy : M.mem y S) (hz : M.mem z S)
    (a : M.atPair G x y) (b : M.atPair G y z) : M.atPair G x z := by
  obtain ⟨u,v⟩ := (j.2 _ _ hx hy).mp a
  have e := ((j.2 _ _ hy hz).mp b).1
  refine (j.2 _ _ hx hz).mpr ⟨c.trans _ _ _ hx hy hz u e,?_⟩
  rintro rfl
  exact v (c.antisym _ _ hx hy u e)

theorem shift (r : FieldLaws M S f m O I) (c : OrderedLaws M S f m W O)
    (j : StrictPart M S W G) (hx : M.mem x S) (hy : M.mem y S) (hz : M.mem z S)
    (a : M.atPair G x y) : M.atPair G (joinVal M f x z) (joinVal M f y z) := by
  obtain ⟨u,v⟩ := (j.2 _ _ hx hy).mp a
  refine (j.2 _ _ (r.addition.closed hx hz) (r.addition.closed hy hz)).mpr
    ⟨?_,fun eq => v (cancel r hx hy hz eq)⟩
  rw [r.addComm _ _ hx hz,r.addComm _ _ hy hz]
  exact c.plus _ _ _ hx hy hz u

theorem positive (r : FieldLaws M S f m O I) (c : OrderedLaws M S f m W O)
    (j : StrictPart M S W G) (hx : M.mem x S) (hy : M.mem y S)
    (a : M.atPair G O x) (b : M.atPair G O y) : M.atPair G O (joinVal M m x y) := by
  obtain ⟨u,v⟩ := (j.2 _ _ r.zero hx).mp a
  obtain ⟨q,t⟩ := (j.2 _ _ r.zero hy).mp b
  exact (j.2 _ _ r.zero (r.product.closed hx hy)).mpr
    ⟨c.times _ _ hx hy u q,product_ne r hx hy v t⟩

end IU13B.ModelBT.Line.Cuts
