import NativeGuest1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}
variable {v : Scale V} {D : Orders v}

variable {F o a b x y : V.obj} {P : Poset V} {G : Set V.obj}

def Dispute (D : Orders v) (T p i j x y : V.obj) :=
  (Has V p i j ∧ ¬∃ s, V.atPair T (V.ordered x y) s ∧ Compatible D.plain p s) ∨
  (Misses D.plain (fun q => Has V q i j) p ∧
    ∃ s, V.atPair T (V.ordered x y) s ∧ Refines D.plain p s)

def Bad (D : Orders v) (o F T a b p : V.obj) :=
  ∃ i j x y, V.mem i V.omegaTwo ∧ V.mem j V.omegaOne ∧
    mark D.plain o a p i x ∧ mark D.plain o b p j y ∧
    Dispute D T p (V.ev F i) j x y

theorem badDP (D : Orders v) (o F T a b : V.obj) :
    DP (singleC V) (Bad D o F T a b) := by
  have c := D.ground_codes.plain
  unfold Bad
  apply DP.some
  apply DP.some
  apply DP.some
  apply DP.some
  apply DP.both
  · slots1634
  apply DP.both
  · slots1634
  refine (markDP c o a (DF.input _).up.up.up.up (DF.here _).up.up.up (DF.here _).up).both ?_
  refine (markDP c o b (DF.input _).up.up.up.up (DF.here _).up.up (DF.here _)).both ?_
  unfold Dispute
  apply DP.either
  · apply DP.both
    · exact DP.atPair (ptsDF V (DF.input _).up.up.up.up)
        ((DF.const _ F).ev (DF.here _).up.up.up) (DF.here _).up.up
    apply DP.neg
    apply DP.some
    apply DP.both
    · slots1634
    apply DP.some
    exact (refinesDP c (DF.here _) (DF.input _).up.up.up.up.up.up).both
      (refinesDP c (DF.here _) (DF.here _).up)
  apply DP.both
  · apply DP.every
    apply DP.imp
    · exact refinesDP c (DF.here _) (DF.input _).up.up.up.up.up
    apply DP.neg
    exact DP.atPair (ptsDF V (DF.here _)) ((DF.const _ F).ev (DF.here _).up.up.up.up)
      (DF.here _).up.up.up
  apply DP.some
  apply DP.both
  · slots1634
  exact refinesDP c (DF.input _).up.up.up.up.up (DF.here _)

theorem no_escape (hp : D.plain.valid p) (m : V.Map F V.omegaTwo v.c)
    (j : V.InjOn F V.omegaTwo)
    (h : ∀ i, V.mem i V.omegaTwo → ∀ x y q, V.atPair T (V.ordered x y) q →
      ¬V.mem (V.app F i) (dom V q))
    (u : Total D.plain o a V.omegaTwo V.omegaTwo p)
    (w : Total D.plain o b V.omegaOne V.omegaTwo p)
    (no : Misses D.plain (Bad D o F T a b) p) : False := by
  obtain ⟨z,S,Z,l,sz,s,co⟩ := capture hp w
  obtain ⟨i,hi,fr,q,e,f⟩ := unseen l.1 m j sz
  obtain ⟨r,x,d,_,mx⟩ := u _ (e.trans l) _ hi
  obtain ⟨n,hn,v,t,k,flip⟩ := reversible d.1 (m.2 _ hi).1 (f.down d)
  obtain ⟨b',y,hb,_,my,c,cv,cb⟩ := co _ ((t.trans d).trans e) _ hn
  have cp := (((cv.trans t).trans d).trans e).trans l
  have find : ∃ s, V.atPair T (V.ordered x y) s ∧ Compatible D.plain c s := by
    by_contra bad
    apply no c cp
    refine ⟨i,n,x,y,hi,hn,InName.mono mx (cv.trans t),InName.mono my cb,?_⟩
    rw [ev_map m hi]
    exact .inl ⟨k.down cv,bad⟩
  obtain ⟨o',ho,z',zc,zo⟩ := find
  obtain ⟨a',ar,del,keep⟩ := flip _ (zc.trans cv)
  have ab := keep _ (zc.trans cb) fun g => fr (s _ hb _ g)
  have ao := keep _ zo (h _ hi _ _ _ ho)
  apply no _ (ar.trans (d.trans (e.trans l)))
  refine ⟨i,n,x,y,hi,hn,InName.mono mx ar,InName.mono my ab,?_⟩
  rw [ev_map m hi]
  exact .inr ⟨del,_,ho,ao⟩
end Lock
end
end IU1634.Native
