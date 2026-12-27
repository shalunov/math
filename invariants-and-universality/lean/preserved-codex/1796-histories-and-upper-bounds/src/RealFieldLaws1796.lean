import SignedOrder1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {S z t v r f m L : M.obj}

structure FieldLaws (M : ZFCModel.{0}) (S f m O I : M.obj) : Prop where
  zero : M.mem O S
  one : M.mem I S
  distinct : I ≠ O
  addition : SignedOp M S f
  product : SignedOp M S m
  addZero : ∀ z, M.mem z S → joinVal M f z O = z
  mulOne : ∀ z, M.mem z S → joinVal M m z I = z
  negate : ∀ z, M.mem z S → ∃ y, M.mem y S ∧ joinVal M f z y = O
  invert : ∀ z, M.mem z S → z ≠ O → ∃ y, M.mem y S ∧ joinVal M m z y = I
  addComm : ∀ z t, M.mem z S → M.mem t S → joinVal M f z t = joinVal M f t z
  mulComm : ∀ z t, M.mem z S → M.mem t S → joinVal M m z t = joinVal M m t z
  addAssoc : ∀ z t v, M.mem z S → M.mem t S → M.mem v S →
    joinVal M f (joinVal M f z t) v = joinVal M f z (joinVal M f t v)
  mulAssoc : ∀ z t v, M.mem z S → M.mem t S → M.mem v S →
    joinVal M m (joinVal M m z t) v = joinVal M m z (joinVal M m t v)
  distrib : ∀ z t v, M.mem z S → M.mem t S → M.mem v S →
    joinVal M m z (joinVal M f t v) = joinVal M f (joinVal M m z t) (joinVal M m z v)

theorem RealLine.invert (o : RealLine s S f m L) (hz : M.mem z S)
    (nz : z ≠ positiveCode (0 : MagnitudeCut s)) :
    ∃ y, M.mem y S ∧ joinVal M m z y = positiveCode (1 : MagnitudeCut s) := by
  obtain ⟨a,b,h⟩ := parts_of s o.signed hz
  have p := h.rep
  have one := positive_rep (1 : MagnitudeCut s)
  rcases h with ⟨r,rfl⟩|⟨_,rfl,n⟩
  · have n : a ≠ 0 := fun e => nz (e ▸ r)
    obtain ⟨v,e⟩ := val_inverse n
    have q := positive_rep v
    exact ⟨_,q.mem o.signed,(o.mul.2 _ _ _ _ _ _ p q).equal one (by grind)⟩
  obtain ⟨v,e⟩ := val_inverse n
  obtain ⟨y,q⟩ := represent 0 v
  exact ⟨_,q.mem o.signed,(o.mul.2 _ _ _ _ _ _ p q).equal one (by grind)⟩

theorem RealLine.field (o : RealLine s S f m L) :
    FieldLaws M S f m (positiveCode (0 : MagnitudeCut s)) (positiveCode (1 : MagnitudeCut s)) := by
  have O := positive_rep (0 : MagnitudeCut s)
  have I := positive_rep (1 : MagnitudeCut s)
  have plus := o.add.2
  have mul := o.mul.2
  refine ⟨O.mem o.signed,I.mem o.signed,?_,o.add.1,o.mul.1,?_,?_,?_,
    fun _ hz => o.invert hz,?_,?_,?_,?_,?_⟩
  · exact fun e => val_nonzero s (MagnitudeCut.unique (ordered_inj e).2)
  · intro x hx
    obtain ⟨_,_,p⟩ := o.reps hx
    exact (plus _ _ _ _ _ _ p O).equal p (by grind)
  · intro x hx
    obtain ⟨_,_,p⟩ := o.reps hx
    exact (mul _ _ _ _ _ _ p I).equal p (by grind)
  · intro x hx
    obtain ⟨a,b,p⟩ := o.reps hx
    obtain ⟨_,q⟩ := represent b a
    exact ⟨_,q.mem o.signed,(plus _ _ _ _ _ _ p q).equal O (by grind)⟩
  · intro x y hx hy
    obtain ⟨_,_,p⟩ := o.reps hx
    obtain ⟨_,_,q⟩ := o.reps hy
    exact (plus _ _ _ _ _ _ p q).equal (plus _ _ _ _ _ _ q p) (by grind)
  · intro x y hx hy
    obtain ⟨_,_,p⟩ := o.reps hx
    obtain ⟨_,_,q⟩ := o.reps hy
    exact (mul _ _ _ _ _ _ p q).equal (mul _ _ _ _ _ _ q p) (by grind)
  · intro x y z' hx hy hz
    obtain ⟨_,_,p⟩ := o.reps hx
    obtain ⟨_,_,q⟩ := o.reps hy
    obtain ⟨_,_,r⟩ := o.reps hz
    exact (plus _ _ _ _ _ _ (plus _ _ _ _ _ _ p q) r).equal
      (plus _ _ _ _ _ _ p (plus _ _ _ _ _ _ q r)) (by grind)
  · intro x y z' hx hy hz
    obtain ⟨_,_,p⟩ := o.reps hx
    obtain ⟨_,_,q⟩ := o.reps hy
    obtain ⟨_,_,r⟩ := o.reps hz
    exact (mul _ _ _ _ _ _ (mul _ _ _ _ _ _ p q) r).equal
      (mul _ _ _ _ _ _ p (mul _ _ _ _ _ _ q r)) (by grind)
  intro x y z' hx hy hz
  obtain ⟨_,_,p⟩ := o.reps hx
  obtain ⟨_,_,q⟩ := o.reps hy
  obtain ⟨_,_,r⟩ := o.reps hz
  exact (mul _ _ _ _ _ _ p (plus _ _ _ _ _ _ q r)).equal
    (plus _ _ _ _ _ _ (mul _ _ _ _ _ _ p q) (mul _ _ _ _ _ _ p r)) (by grind)

end IU1796.History
