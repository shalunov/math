import IU11122LineOpenEvents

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

/-- An outer open event u and the complement of an inner closed
event vᶜ. Their overlap lies in a measurable error set of mass ≤1/m. -/
def Sandwich (V : ZFCModel.{0}) (S c η a m u v w : V.obj) :=
  V.mem u c ∧ OpenOnLine V S u ∧ V.mem v c ∧ OpenOnLine V S v ∧
  V.mem w c ∧ Small V η w m ∧ V.sub a u ∧
  (∀ z, V.mem z S → ¬ V.mem z a → V.mem z v) ∧
  ∀ z, V.mem z u → V.mem z v → V.mem z w

def LineRegular (V : ZFCModel.{0}) (S c η a : V.obj) :=
  V.mem a c ∧ ∀ m : N V, 0 < m → ∃ u v w, Sandwich V S c η a m.val u v w


def GuardedSmall (V : ZFCModel.{0}) (η w m : V.obj) :=
  ∃ t, V.atPair η w t ∧ ¬ V.mem (V.ordered V.one m) t

theorem dGuardedSmall (V : ZFCModel.{0}) (η w m : Nat) :
    V.D (fun z => GuardedSmall V (z η) (z w) (z m)) := by
  unfold GuardedSmall
  repeat' first | apply D.some | apply D.both | apply D.atPair | apply D.neg |
    apply liftatom | apply tOrdered | apply tIndex | apply tOne

theorem guarded_small_iff (pr : Probability V.toSets S c η) (mw : V.mem w c) :
    GuardedSmall V η w n ↔ Small V η w n := by
  obtain ⟨_,mg⟩ := pr.2.1
  constructor
  · rintro ⟨t,g,no⟩
    unfold Small
    rwa [map_at mg g]
  exact fun no => ⟨_,(mg.2 _ mw).2,no⟩

def RawRegular (V : ZFCModel.{0}) (S c η a : V.obj) :=
  V.mem a c ∧ ∀ m, V.mem m V.omega → m ≠ V.empty →
    ∃ u v w, V.mem u c ∧ OpenOnLine V S u ∧ V.mem v c ∧ OpenOnLine V S v ∧
      V.mem w c ∧ GuardedSmall V η w m ∧ V.sub a u ∧
      (∀ z, V.mem z S → ¬ V.mem z a → V.mem z v) ∧
      ∀ z, V.mem z u → V.mem z v → V.mem z w

theorem dRawRegular (V : ZFCModel.{0}) (S c η a : Nat) :
    V.D (fun z => RawRegular V (z S) (z c) (z η) (z a)) := by
  unfold RawRegular
  repeat' first | apply dOpenOnLine | apply dGuardedSmall | apply D.sub | apply D.atom |
    apply D.neg | apply D.some | apply D.both | apply D.every | apply D.imp |
    apply liftatom | apply lifteq | apply tIndex | apply tOmega | apply tEmpty

theorem raw_regular_iff (pr : Probability V.toSets S c η) :
    RawRegular V S c η a ↔ LineRegular V S c η a := by
  constructor
  · rintro ⟨ma,h⟩
    refine ⟨ma,fun m hm => ?_⟩
    obtain ⟨u,v,w,mu,ou,mv,ov,mw,sm,t⟩ := h _ m.num (N.pos.mp hm)
    exact ⟨u,v,w,mu,ou,mv,ov,mw,(guarded_small_iff pr mw).mp sm,t⟩
  rintro ⟨ma,h⟩
  refine ⟨ma,fun m mn hm => ?_⟩
  obtain ⟨u,v,w,mu,ou,mv,ov,mw,sm,t⟩ := h ⟨m,mn⟩ (N.pos.mpr hm)
  exact ⟨u,v,w,mu,ou,mv,ov,mw,(guarded_small_iff pr mw).mpr sm,t⟩

theorem regular_class (pr : Probability V.toSets S c η) :
    ∃ R, ∀ a, V.mem a R ↔ LineRegular V S c η a := by
  obtain ⟨R,h⟩ := V.cut c (push S (push c (V.env η)))
    (fun z => RawRegular V (z 1) (z 2) (z 3) (z 0)) (dRawRegular V 1 2 3 0)
  exact ⟨R,fun a => (h _).trans ((and_iff_right_of_imp fun k =>
    (show RawRegular V S c η a from k).1).trans (raw_regular_iff pr))⟩

theorem regular_complement (pr : Probability V.toSets S c η)
    (reg : LineRegular V S c η a) (dif : Diff V.toSets S a b) :
    LineRegular V S c η b := by
  refine ⟨pr.1.2.2.1 _ _ _ pr.1.2.1 reg.1 dif,fun m hm => ?_⟩
  obtain ⟨u,v,w,mu,ou,mv,ov,mw,sm,up,lo,err⟩ := reg.2 m hm
  exact ⟨v,u,w,mv,ov,mu,ou,mw,sm,fun z h =>
    lo _ ((dif _).mp h).1 ((dif _).mp h).2,fun z sz no => up _ (Classical.byContradiction
      fun miss => no ((dif _).mpr ⟨sz,miss⟩)),fun z i j => err z j i⟩

theorem regular_cup (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (pr : Probability V.toSets S c η)
    (ra : LineRegular V S c η a) (rb : LineRegular V S c η b)
    (un : UnionOf V.toSets a b e) : LineRegular V S c η e := by
  obtain ⟨f,mf,uf⟩ := prefix_event_pair pr.1 ra.1 rb.1
  have eq : f=e := V.laws.ext _ _ fun z => (uf z).trans (un z).symm
  refine ⟨eq ▸ mf,fun m hm => ?_⟩
  obtain ⟨u,v,w,mu,ou,mv,ov,mw,sw,au,av,ew⟩ := ra.2 _ (double_pos hm)
  obtain ⟨i,j,k,mi,oi,mj,oj,mk,sk,bi,bj,ek⟩ := rb.2 _ (double_pos hm)
  obtain ⟨U,mU,hU⟩ := prefix_event_pair pr.1 mu mi
  obtain ⟨W,mW,hW⟩ := prefix_event_pair pr.1 mw mk
  obtain ⟨T,hT⟩ := intersection V.laws v j
  refine ⟨U,T,W,mU,open_line_pair ou oi hU,cap_event V.laws pr.1 mv mj hT,
    open_line_cap hs ov oj hT,mW,small_cup pr mw mk hW hm sw sk,?_,?_,?_⟩
  · exact fun z m => (hU _).mpr (((un _).mp m).imp (au z) (bi z))
  · exact fun z sz no => (hT _).mpr ⟨av _ sz (fun h => no ((un _).mpr (.inl h))),
      bj _ sz (fun h => no ((un _).mpr (.inr h)))⟩
  intro z zu zt
  obtain ⟨zv,zj⟩ := (hT _).mp zt
  exact (hW _).mpr (((hU _).mp zu).imp (fun h => ew _ h zv) (fun h => ek _ h zj))

end
end IU11122
