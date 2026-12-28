import NativeSaturation1634

/-! A strengthening in the product whose remaining decisions all lie
on one countable ground graph. The graph is single valued in the case
of a directed second factor. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

noncomputable section
variable {V : ZFCModel.{0}} {P Q R : Poset V} {p q r s A B U S a o : V.obj}

def DirectedOrder (Q : Poset V) :=
  ∀ i j, Q.valid i → Q.valid j → Compatible Q i j

def SingleValued (V : ZFCModel.{0}) (T : V.obj) :=
  ∀ x y z, V.atPair T x y → V.atPair T x z → y = z

def Useful (V : ZFCModel.{0}) (b : Prop) (T : V.obj) :=
  V.AtMost T V.omega ∧ (b → SingleValued V T)

def Thin (R : Poset V) (b : Prop) (o a A B p : V.obj) :=
  ∃ T, Useful V b T ∧ ∀ x y, V.mem x A → V.mem y B →
    (∃ q, Refines R q p ∧ mark R o a q x y) → V.atPair T x y

theorem thinDP (e : Coded V R) (b : Prop) (o a A B : V.obj) :
    DP (singleC V) (Thin R b o a A B) := by
  unfold Thin
  apply DP.some
  apply DP.both
  · by_cases h : b
    · simp only [Useful,h,true_implies,SingleValued]
      apply DP.both
      · exact DP.bound (DF.here _) (DF.const _ _)
      slots1634
    · simp only [Useful,h,false_implies,and_true]
      exact DP.bound (DF.here _) (DF.const _ _)
  apply DP.every
  apply DP.every
  apply DP.imp
  · slots1634
  apply DP.imp
  · slots1634
  apply DP.imp
  · apply DP.some
    exact (refinesDP e (DF.here _) (DF.input _).up.up.up.up).both
      (markDP e o a (DF.here _) (DF.here _).up.up (DF.here _).up)
  slots1634

theorem thin_below (c : Coded V P) (d : Coded V Q) (e : Coded V R)
    (w : Boxed P Q R) (cl : Closed P) (cc : Chain Q V.omega)
    (sz : V.AtMost A V.omega) (hp : R.valid p) (u : Misses R (doubleMark R o a A B) p) :
    ∃ v, Refines R v p ∧ Thin R (DirectedOrder Q) o a A B v := by
  obtain ⟨i,j,hi,hj,rfl⟩ := w.decompose p hp
  obtain ⟨S,s,l,m⟩ := saturate c d e w o a A B i j
  obtain ⟨r,ri,k⟩ := close_family c d cl cc w hi sz s l
  have size := family_size d cc w sz s l
  obtain ⟨T,hT⟩ := V.cartesian A B
  obtain ⟨D,z,n⟩ := image_sub (F:=fun t => V.ordered (arg V t) (res V t))
    (fun a => (argDF V a).ordered (resDF V a)) S T (fun t ht =>
      (hT _).mpr ⟨_,_,(s _ ht).2.2.1,(s _ ht).2.2.2.1,rfl⟩)
  have rj := (w.refine ri.1 hj hi hj).mpr ⟨ri,self hj⟩
  refine ⟨w.pack r j,rj,D,⟨IU16410.ZFCModel.trans n size,?_⟩,?_⟩
  · intro h x y y' g f
    obtain ⟨t,ht,tg⟩ := (z _).mp g
    obtain ⟨t',ht',tf⟩ := (z _).mp f
    by_cases eq : t = t'
    · subst t'
      exact (ordered_inj (M:=V) (tg.symm.trans tf)).2
    apply False.elim
    apply (l _ _ ht ht' eq).2 _ (h _ _ (s _ ht).2.1.1 (s _ ht').2.1.1)
    exact (ordered_inj (M:=V) tg).1.trans (ordered_inj (M:=V) tf).1.symm
  · rintro x y hx hy ⟨v,b,mv⟩
    obtain ⟨p',q',hp',hq',rfl⟩ := w.decompose v b.1
    obtain ⟨pr,qj⟩ := (w.refine hp' hq' ri.1 hj).mp b
    by_contra no
    have get := m _ _ _ _ (pr.trans ri) qj hx hy mv
    apply no
    apply (z _).mpr
    refine ⟨_,get ?_,by simp only [arg,res,datum,π₀_pair,π₁_pair]⟩
    intro t ht
    simp only [apart,hard,soft,arg,datum,π₀_pair,π₁_pair]
    refine ⟨.inl (pr.trans (k t ht)),?_⟩
    rintro eq ⟨b',l₁,l₂⟩
    have cont := s _ ht
    have a₁ := (w.refine hp' l₁.1 hp' hq').mpr ⟨self hp',l₁⟩
    have a₂ := (w.refine hp' l₁.1 cont.1.1 cont.2.1.1).mpr ⟨pr.trans (k t ht),l₂⟩
    have g₂ := InName.mono cont.2.2.2.2 a₂
    subst x
    apply u _ (a₁.trans (b.trans rj))
    refine ⟨_,_,_,hx,hy,cont.2.2.2.1,?_,InName.mono mv a₁,g₂⟩
    intro e'
    apply no
    apply (z _).mpr
    refine ⟨t,ht,?_⟩
    rw [e']

end
end IU1634.Native
