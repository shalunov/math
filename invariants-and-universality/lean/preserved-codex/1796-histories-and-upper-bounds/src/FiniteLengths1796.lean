import LengthFrames1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R d σ f g W U A x y z : M.obj} (G : GroupCode M)

/-- Only the norm estimates used for stability under the three operations.
    Scalar parameters in this stage are nonnegative cuts. -/
structure LengthRules (Q R d σ f g : M.obj) : Prop where
  add : RealOp M Q R f Radius.sum
  times : RealOp M Q R g Times
  line : CutLine M Q R
  norm : M.Map d G.carrier R
  scale : Action G R σ
  inv : ∀ x, M.mem x G.carrier → M.app d (G.inverse x) = M.app d x
  triangle : ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
    M.sub (joinVal M f (M.app d x) (M.app d y)) (M.app d (G.prod x y))
  homogeneous : ∀ a x, M.mem a R → M.mem x G.carrier →
    M.app d (joinVal M σ a x) = joinVal M g a (M.app d x)

def BoundedRow (M : ZFCModel.{0}) (U d x : M.obj) :=
  ∃ a : Radius M, Large M U (fun i => M.mem (frac a) (M.app d (M.app x i)))

def BoundCode (M : ZFCModel.{0}) (Q U d x : M.obj) :=
  ∃ a B, M.mem a Q ∧ M.mem B U ∧ ∀ i y z, M.mem i B → M.atPair x i y →
    M.atPair d y z → M.mem a z

theorem bound_iff (q : Fractions M Q) (u : MaxFIP M W U)
    (h : M.Map x W X) (n : M.Map d X R) :
    BoundCode M Q U d x ↔ BoundedRow M U d x := by
  constructor
  · rintro ⟨a,B,ha,t,e⟩
    obtain ⟨r,rfl⟩ := (q _).mp ha
    exact ⟨r,B,t,fun _ k => e _ _ _ k (h.2 _ (u.sub t _ k)).2
      (n.2 _ (h.2 _ (u.sub t _ k)).1).2⟩
  · rintro ⟨a,B,t,e⟩
    refine ⟨_,B,q.has a,t,?_⟩
    intro i y z hi j l
    rw [← map_at n l,← map_at h j]
    exact e _ hi

theorem BoundedRow.add (h : LengthRules G Q R d σ f g) (u : MaxFIP M W U)
    (mx : M.Map x W G.carrier) (my' : M.Map y W G.carrier)
    (l : BoundedRow M U d x) (r : BoundedRow M U d y)
    (e : ∀ i, M.mem i W → M.app z i = G.prod (M.app x i) (M.app y i)) :
    BoundedRow M U d z := by
  obtain ⟨a,p⟩ := l
  obtain ⟨b,t⟩ := r
  obtain ⟨c,k⟩ := radius_sum_exists a b
  obtain ⟨w,j⟩ := greater_fraction c
  obtain ⟨B,s,v⟩ := p.both t u
  refine ⟨w,B,s,?_⟩
  intro i hi
  have m := u.sub s _ hi
  have l' := (mx.2 _ m).1
  have r' := (my'.2 _ m).1
  rw [e _ m]
  exact h.triangle _ _ l' r' _
    ((h.add.2.2 _ _ (h.norm.2 _ l').1 (h.norm.2 _ r').1 w).mpr
      ⟨a,b,c,(v _ hi).1,(v _ hi).2,k,j⟩)

theorem BoundedRow.scale (h : LengthRules G Q R d σ f g) (u : MaxFIP M W U)
    (mx : M.Map x W G.carrier) (l : BoundedRow M U d x)
    {a : M.obj} (ha : M.mem a R)
    (e : ∀ i, M.mem i W → M.app z i = joinVal M σ a (M.app x i)) :
    BoundedRow M U d z := by
  obtain ⟨b,B,s,v⟩ := l
  obtain ⟨r,k⟩ := ((h.line _).mp ha).finite
  obtain ⟨c,t⟩ := times_exists r b
  obtain ⟨w,j⟩ := greater_fraction c
  refine ⟨w,B,s,?_⟩
  intro i hi
  have m := u.sub s _ hi
  have l' := (mx.2 _ m).1
  rw [e _ m,h.homogeneous _ _ ha l']
  exact (h.times.2.2 _ _ ha (h.norm.2 _ l').1 w).mpr ⟨r,b,c,k,v _ hi,t,j⟩

end IU1796.History
