import IU11122SignedLineRegularity

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}

/-- Off the open error set h the two truth values of a rational ray
are both relatively open. Only the graph of the actual map is tested. -/
def RayOff (V : ZFCModel.{0}) (S f q h : V.obj) :=
  ∃ u v, OpenOnLine V S u ∧ OpenOnLine V S v ∧
    ∀ x y, V.atPair f x y → ¬ V.mem x h →
      ((V.mem q y ↔ V.mem x u) ∧ (¬ V.mem q y ↔ V.mem x v))

theorem dRayOff (V : ZFCModel.{0}) (S f q h : Nat) :
    V.D (fun z => RayOff V (z S) (z f) (z q) (z h)) := by
  unfold RayOff
  repeat' first | apply dOpenOnLine | apply D.atom | apply D.atPair | apply D.iff |
    apply D.neg | apply D.imp | apply D.both | apply D.every | apply D.some

theorem one_ray_lusin (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η)
    (mf : Meas V.toSets S c S c f) (q : V.obj) (hm : 0 < M) :
    ∃ h, V.mem h c ∧ OpenOnLine V S h ∧ Small V η h M.val ∧ RayOff V S f q h := by
  obtain ⟨t,mt,rt⟩ := realize_observed rc.1 (obs_ray rc q)
  obtain ⟨a,ma,pa⟩ := mf.2 _ mt
  obtain ⟨u,v,w,mu,ou,mv,ov,mw,sm,up,lo,err⟩ :=
    (signed_line_regularity hs rc law ma).2 _ hm
  obtain ⟨h,cap⟩ := intersection V.laws u v
  have mh := cap_event V.laws rc.1 mu mv cap
  have sh := small_lower law.1 mh mw (fun z hz =>
    err _ ((cap _).mp hz).1 ((cap _).mp hz).2) sm
  refine ⟨h,mh,open_line_cap hs ou ov cap,sh,u,v,ou,ov,?_⟩
  intro x y xy no
  obtain ⟨sx,sy⟩ := pair_domain mf.1 xy
  have rd : V.mem x a ↔ V.mem q y := by
    rw [pa x,map_at mf.1 xy,rt,and_iff_right sx,and_iff_right sy]
  have dis : ¬ (V.mem x u ∧ V.mem x v) := fun e => no ((cap _).mpr e)
  by_cases mem : V.mem q y
  · have xu := up _ (rd.mpr mem)
    exact ⟨iff_of_true mem xu,iff_of_false (not_not.mpr mem) (fun xv => dis ⟨xu,xv⟩)⟩
  have xv := lo _ sx (fun h => mem (rd.mp h))
  exact ⟨iff_of_false mem (fun xu => dis ⟨xu,xv⟩),iff_of_true mem xv⟩

def LusinRow (V : ZFCModel.{0}) (S η f e d m n h : V.obj) :=
  (V.mem n m ∧ h = V.empty) ∨
    ∃ i q k, V.mem i V.omega ∧ NatAdd V.toSets m i n ∧ V.atPair e i q ∧
      V.atPair d (V.succ n) k ∧ GuardedSmall V η h k ∧ OpenOnLine V S h ∧ RayOff V S f q h

theorem dLusinRow (V : ZFCModel.{0}) (S η f e d m n h : Nat) :
    V.D (fun z => LusinRow V (z S) (z η) (z f) (z e) (z d) (z m) (z n) (z h)) := by
  unfold LusinRow
  repeat' first | apply dOpenOnLine | apply dGuardedSmall | apply dRayOff | apply liftNatAdd |
    apply D.atom | apply D.atPair | apply D.some | apply D.both | apply D.either | apply liftatPair |
    apply liftatom | apply lifteq | apply tIndex | apply tOmega | apply tEmpty | apply tSucc

theorem lusin_roster (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η) (mf : Meas V.toSets S c S c f)
    (me : V.Map e V.omega Q) (dy : Dyadic V d) (m : N V) :
    ∃ g, V.Map g V.omega c ∧ ∀ n, V.mem n V.omega →
      LusinRow V S η f e d m.val n (V.app g n) := by
  obtain ⟨r,rel⟩ := V.relate V.omega c
    (push S (push η (push f (push e (push d (V.env m.val))))))
    (fun z => LusinRow V (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 0) (z 1))
    (dLusinRow V 5 6 7 8 9 10 0 1)
  change V.Rel V.omega c r (LusinRow V S η f e d m.val) at rel
  apply select rel
  intro n mn
  let j : N V := ⟨n,mn⟩
  by_cases lt : j < m
  · exact ⟨_,empty_measurable_line rc.1,.inl ⟨N.lt.mp lt,rfl⟩⟩
  obtain ⟨i,eq⟩ := gap (le_of_not_gt lt)
  have sn := V.laws.infinity.1.2 _ mn
  have pos := dy.pos (⟨V.succ n,sn⟩ : N V)
  obtain ⟨h,mh,op,sm,off⟩ := one_ray_lusin hs rc law mf (V.app e i.val) pos
  exact ⟨h,mh,.inr ⟨i.val,_,_,i.num,add_iff.mpr (congrArg N.val eq.symm),
    (me.2 _ i.num).2,(dy.map.2 _ sn).2,(guarded_small_iff law.1 mh).mpr sm,op,off⟩⟩

end
end IU11122
