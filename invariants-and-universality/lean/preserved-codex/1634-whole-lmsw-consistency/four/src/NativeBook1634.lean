import NativeFirstScale1634

/-! A small ground table of positive decisions below one condition.
Each entry remembers the lifted condition of the ccc factor. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

noncomputable section
variable {V : ZFCModel.{0}} {P Q R : Poset V} {A Y o a u p : V.obj}

def Hit (R : Poset V) (T x v : V.obj) := ∃ q, V.atPair T x q ∧ Refines R v q

def Book (R : Poset V) (o a A Y p : V.obj) :=
  ∃ T, V.sub T Y ∧ V.AtMost T V.omega ∧
    ∀ x v, V.mem x A → Refines R v p →
      (Hit R T x v → mark R o a v x V.empty) ∧
      (mark R o a v x V.empty → ∃ b, Refines R b v ∧ Hit R T x b)

theorem hitDP (e : Coded V R) : Internal3 V (Hit R) := by
  intro X C T x v i j k
  apply DP.some
  exact (DP.atPair i.up j.up (DF.here _)).both (refinesDP e k.up (DF.here _))

theorem bookDP (e : Coded V R) (o a A Y : V.obj) :
    DP (singleC V) (Book R o a A Y) := by
  unfold Book
  apply DP.some
  apply DP.both (DP.sub (DF.here _) (DF.const _ Y))
  apply DP.both (DP.bound (DF.here _) (DF.const _ V.omega))
  apply DP.every
  apply DP.every
  apply DP.imp
  · slots1634
  apply DP.imp (refinesDP e (DF.here _) (DF.input _).up.up.up)
  apply DP.both
  · exact (hitDP e (DF.here _).up.up (DF.here _).up (DF.here _)).imp
      (markDP e o a (DF.here _) (DF.here _).up (DF.const _ V.empty))
  apply DP.imp (markDP e o a (DF.here _) (DF.here _).up (DF.const _ V.empty))
  apply DP.some
  exact (refinesDP e (DF.here _) (DF.here _).up).both
    (hitDP e (DF.here _).up.up.up (DF.here _).up.up (DF.here _))

def Top (P : Poset V) (u : V.obj) :=
  P.valid u ∧ ∀ p, P.valid p → Refines P p u

theorem book_below (c : Coded V P) (d : Coded V Q) (e : Coded V R)
    (w : Boxed P Q R) (cl : Closed P) (cc : Chain Q V.omega) (hu : Top P u)
    (sz : V.AtMost A V.omega) (y : ∀ x q, V.mem x A → Q.valid q →
      V.atPair Y x (w.pack u q)) (hp : R.valid p) (o a : V.obj) :
    ∃ v, Refines R v p ∧ Book R o a A Y v := by
  obtain ⟨i,j,hi,hj,rfl⟩ := w.decompose p hp
  obtain ⟨S,s,l,m⟩ := saturate c d e w o a A (V.singleton V.empty) i j
  obtain ⟨r,ri,k⟩ := close_family c d cl cc w hi sz s l
  have size := family_size d cc w sz s l
  obtain ⟨T,z,n⟩ := image_sub (F:=fun t => V.ordered (arg V t) (w.pack u (soft V t)))
    (fun b => (argDF V b).ordered (w.internal (DF.const _ u) (softDF V b))) S Y
    (fun _ h => y _ _ (s _ h).2.2.1 (s _ h).2.1.1)
  have sub : V.sub T Y := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := (z _).mp hx
    exact y _ _ (s _ ht).2.2.1 (s _ ht).2.1.1
  refine ⟨_,(w.refine ri.1 hj hi hj).mpr ⟨ri,self hj⟩,T,sub,
    IU16410.ZFCModel.trans n size,?_⟩
  intro x v hx hv
  obtain ⟨p',q',hp',hq',rfl⟩ := w.decompose v hv.1
  obtain ⟨pr,qj⟩ := (w.refine hp' hq' ri.1 hj).mp hv
  constructor
  · rintro ⟨q,b,g⟩
    obtain ⟨t,ht,eq⟩ := (z _).mp b
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
    have l := s _ ht
    have ql := ((w.refine hp' hq' hu.1 l.2.1.1).mp g).2
    have h := InName.mono l.2.2.2.2 ((w.refine hp' hq' l.1.1 l.2.1.1).mpr
      ⟨pr.trans (k _ ht),ql⟩)
    have eq' := ((V.laws.pair_spec _ _ _).mp l.2.2.2.1).elim id id
    rw [eq'] at h
    exact h
  · intro mv
    have get : ∃ t, V.mem t S ∧ x = arg V t ∧ Compatible Q q' (soft V t) := by
      by_contra no
      have b := m _ _ _ _ (pr.trans ri) qj hx ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) mv
      have val : V.mem (datum V p' q' x V.empty) S := by
        apply b
        intro t ht
        simp only [apart,hard,soft,arg,datum,π₀_pair,π₁_pair]
        exact ⟨.inl (pr.trans (k t ht)),fun l m => no ⟨t,ht,l,m⟩⟩
      apply no
      refine ⟨_,val,?_,?_⟩
      · simp only [arg,datum,π₀_pair,π₁_pair]
      · simp only [soft,datum,π₀_pair,π₁_pair]
        exact ⟨_,self hq',self hq'⟩
    obtain ⟨t,ht,rfl,b,hb,g⟩ := get
    refine ⟨_,(w.refine hp' hb.1 hp' hq').mpr ⟨self hp',hb⟩,_,(z _).mpr ⟨t,ht,rfl⟩,?_⟩
    exact (w.refine hp' hb.1 hu.1 g.2.1).mpr ⟨hu.2 _ hp',g⟩
end
end IU1634.Native
