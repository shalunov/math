import RealFieldLaws1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {S z t v r f m L : M.obj}

theorem SignedOp.closed (p : SignedOp M S f) (hz : M.mem z S) (ht : M.mem t S) :
    M.mem (joinVal M f z t) S := by
  obtain ⟨_,q,k⟩ := p
  exact (k.2 _ (prod_hit q hz ht)).1

theorem RealLine.shift (o : RealLine s S f m L) (hz : M.mem z S) (a b : MagnitudeCut s) :
    M.atPair L (joinVal M f z (positiveCode a)) (joinVal M f z (positiveCode b)) ↔ a ≤ b := by
  obtain ⟨u,w,p⟩ := o.reps hz
  rw [o.compare (o.add.2 _ _ _ _ _ _ p (positive_rep a)) (o.add.2 _ _ _ _ _ _ p (positive_rep b)),
    show u+a+(w+0) = (u+w)+a by grind,show w+0+(u+b) = (u+w)+b by grind]
  exact ⟨val_cancel_add _,val_add (val_refl _)⟩

structure OrderedLaws (M : ZFCModel.{0}) (S f m L O : M.obj) : Prop where
  rel : ∀ x y, M.atPair L x y → M.mem x S ∧ M.mem y S
  total : ∀ x y, M.mem x S → M.mem y S → M.atPair L x y ∨ M.atPair L y x
  antisym : ∀ x y, M.mem x S → M.mem y S → M.atPair L x y → M.atPair L y x → x = y
  trans : ∀ x y z, M.mem x S → M.mem y S → M.mem z S →
    M.atPair L x y → M.atPair L y z → M.atPair L x z
  plus : ∀ x y z, M.mem x S → M.mem y S → M.mem z S →
    M.atPair L x y → M.atPair L (joinVal M f z x) (joinVal M f z y)
  times : ∀ x y, M.mem x S → M.mem y S → M.atPair L O x → M.atPair L O y →
    M.atPair L O (joinVal M m x y)

theorem RealLine.ordered (o : RealLine s S f m L) :
    OrderedLaws M S f m L (positiveCode (0 : MagnitudeCut s)) := by
  have plus := o.add.2
  have fl := o.field
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x y h
    obtain ⟨i,j,p,q,g⟩ := o.order.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj g
    exact ⟨p,q⟩
  · intro x y hx hy
    obtain ⟨a,b,p⟩ := o.reps hx
    obtain ⟨c,d,q⟩ := o.reps hy
    rw [o.compare p q,o.compare q p,Lean.Grind.Semiring.add_comm c,Lean.Grind.Semiring.add_comm d]
    exact val_compare _ _
  · intro x y hx hy
    obtain ⟨a,b,p⟩ := o.reps hx
    obtain ⟨c,d,q⟩ := o.reps hy
    rw [o.compare p q,o.compare q p,Lean.Grind.Semiring.add_comm c,Lean.Grind.Semiring.add_comm d]
    exact fun h k => p.equal q (val_unique h k)
  · intro x y v' hx hy hv i j
    obtain ⟨a,b,p⟩ := o.reps hx
    obtain ⟨c,d,q⟩ := o.reps hy
    obtain ⟨u,w,r⟩ := o.reps hv
    have k := val_add ((o.compare p q).mp i) ((o.compare q r).mp j)
    rw [show a+d+(c+w) = c+d+(a+w) by grind,
      show b+c+(d+u) = c+d+(b+u) by grind] at k
    exact (o.compare p r).mpr (val_cancel_add _ k)
  · intro x y w hx hy hw h
    obtain ⟨a,k⟩ := (o.order.2 _ _ hx hy).mp h
    have av := (positive_rep a).mem o.signed
    exact (o.order.2 _ _ (fl.addition.closed hw hx) (fl.addition.closed hw hy)).mpr
      ⟨a,(fl.addAssoc _ _ _ hw hx av).trans (congrArg (joinVal M f w) k)⟩
  intro x y hx hy h k
  obtain ⟨a,i⟩ := (o.order.2 _ _ fl.zero hx).mp h
  obtain ⟨b,j⟩ := (o.order.2 _ _ fl.zero hy).mp k
  have ab (c : MagnitudeCut s) := (fl.addComm _ _ fl.zero ((positive_rep c).mem o.signed)).trans
    (fl.addZero _ ((positive_rep c).mem o.signed))
  rw [ab] at i j
  subst x y
  have prod := o.mul.2 _ _ _ _ _ _ (positive_rep a) (positive_rep b)
  exact (o.order.2 _ _ fl.zero (prod.mem o.signed)).mpr ⟨a*b,
    (ab _).trans ((positive_rep (a*b)).equal prod (by grind))⟩

end IU1796.History
