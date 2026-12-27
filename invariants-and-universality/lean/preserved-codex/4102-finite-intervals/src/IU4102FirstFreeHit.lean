import IU4102FirstFreeMap
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem fixedPathHit (H : ZF V)
    {w a L C E Q W P A G K M i R x y f g : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (b : FixedHardware w a L C E W P A G K M) (ia : i ∈ a) (li : lim i)
    (pr : ReadPast w C i R) (distinct : ∀ j t, val R j t → DistinctNodes E j t)
    (gx : RealRoster w x) (gy : RealRoster w y)
    (left : AddressLimitRoster w C L W R i x f) (right : AddressLimitRoster w C L W R i y g) :
    hit E i f g ↔ RosterSubset x y := by
  have exactPath {k l s t : V} (ks : val f k s) (lt : val g l t) :
      ∃ p q, val x k p ∧ val y l q ∧ (rel E i s t ↔ p = q) := by
    obtain ⟨_,p,kp,op⟩ := (left.2 k s).mp ks
    obtain ⟨_,q,lq,oq⟩ := (right.2 l t).mp lt
    exact ⟨p,q,kp,lq,fixedLimitPathExact H hw ha lad tw ia li pr.family pr.typedRows b.words
      (b.layout.omegaSlots i ia li) (fun _ j t _ jt => distinct j t jt)
      (typed (realRosterPaths H hw gx) kp).2 (typed (realRosterPaths H hw gy) lq).2 op oq⟩
  constructor
  · intro h k p kp
    obtain ⟨s,ks⟩ := total left.1 (typed gx kp).1
    obtain ⟨l,t,lt,st⟩ := h k s ks
    obtain ⟨p',q,kp',lq,e⟩ := exactPath ks lt
    exact ⟨l,((e.mp st).symm.trans (unique gx kp' kp)) ▸ lq⟩
  · intro h k s ks
    obtain ⟨_,p,kp,_⟩ := (left.2 k s).mp ks
    obtain ⟨l,lp⟩ := h k p kp
    obtain ⟨t,lt⟩ := total right.1 (typed gy lp).1
    obtain ⟨p',q,kp',lq,e⟩ := exactPath ks lt
    exact ⟨l,t,lt,e.mpr ((unique gx kp' kp).trans (unique gy lp lq))⟩

theorem fixedFirstHit (H : ZF V)
    {w a L C E Q W P A G K M i R x y f g D D' S T : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (b : FixedHardware w a L C E W P A G K M) (ia : i ∈ a)
    (pr : ReadPast w C i R) (distinct : ∀ j t, val R j t → DistinctNodes E j t)
    (gx : RealRoster w x) (gy : RealRoster w y)
    (rd : RawAddressData w a D) (rd' : RawAddressData w a D')
    (ds : val D i S) (dt : val D' i T)
    (sx : FirstEntry w a L W i x S) (ty : FirstEntry w a L W i y T)
    (left : AddressStep w C a L W A G K M P D i R f)
    (right : AddressStep w C a L W A G K M P D' i R g) :
    hit E i f g ↔ RosterSubset x y := by
  have ne : i ≠ a := fun h => noSelfMem H a (h ▸ ia)
  have l := left.resolve_left fun h => ne h.1
  have r := right.resolve_left fun h => ne h.1
  by_cases si : ∃ j, succ j i
  · obtain ⟨j,sj⟩ := si
    have pi : ¬ void i := fun h => h j (succMem sj)
    have nl : ¬ lim i := fun h => h.2 ⟨j,sj⟩
    have no : ¬ (void i ∨ lim i) := fun h => h.elim pi nl
    obtain ⟨_,u,bu,us⟩ := sx.resolve_left fun h => no h.1
    obtain ⟨_,v,bv,vt⟩ := ty.resolve_left fun h => no h.1
    obtain ⟨j',sj',sl⟩ := (l.2.resolve_left fun e => pi e.1).resolve_right fun e => nl e.1
    obtain ⟨j'',sj'',sr⟩ := (r.2.resolve_left fun e => pi e.1).resolve_right fun e => nl e.1
    have e := succUniq H sj' sj
    have e' := succUniq H sj'' sj
    subst j'; subst j''
    exact (fixedSuccessorHit H hw ha lad tw b ia sj pr distinct rd rd' sl sr ds dt bu.1 bv.1 us vt).trans
      (rosterSubsetBits H gx gy bu bv).symm
  · have e := (sx.resolve_right fun h => si h.1).2
    have e' := (ty.resolve_right fun h => si h.1).2
    subst S; subst T
    by_cases zi : void i
    · have nl : ¬ lim i := fun h => h.1 zi
      have e := unique rd.family (l.2.resolve_right
        (fun h => h.elim (fun ⟨j,s,_⟩ => si ⟨j,s⟩) (fun h => nl h.1))).2 ds
      have e' := unique rd'.family (r.2.resolve_right
        (fun h => h.elim (fun ⟨j,s,_⟩ => si ⟨j,s⟩) (fun h => nl h.1))).2 dt
      subst f; subst g
      exact realRosterHit H tw (.inl ia) zi
        (retype gx fun _ _ v => (zeroCode tw (.inl ia) zi).mpr (typed gx v).2)
    · obtain ⟨li,p,ip,hp⟩ := (l.2.resolve_left fun h => zi h.1).resolve_left fun ⟨j,s,_⟩ => si ⟨j,s⟩
      obtain ⟨_,q,iq,hq⟩ := (r.2.resolve_left fun h => zi h.1).resolve_left fun ⟨j,s,_⟩ => si ⟨j,s⟩
      exact fixedPathHit H hw ha lad tw b ia li pr distinct gx gy
        ((unique rd.family ip ds) ▸ hp) ((unique rd'.family iq dt) ▸ hq)

theorem firstFreeEvaluation (H : ZF V)
    {w a L C E Q W P A G K M X B i D₀ J₀ D J S f : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (b : FixedBank w a L C E W P A G K M X B) (ia : i ∈ a)
    (anchor : val B D₀ J₀) (ch : ChangeAt a D₀ i S D) (ev : val B D J)
    (if' : val J i f) :
    (∀ j, j ∈ i → ∀ g, val J j g ↔ val J₀ j g) ∧
      ∃ R, past J₀ i R ∧ AddressStep w C a L W A G K M P D i R f := by
  obtain ⟨dx,run⟩ := (b.eval D J).mp ev
  have before := actualRawPrefixLocality H hw ha lad tw b.layout ((b.raw D).mp dx) (.inl ia)
    b.defaults b.codes b.first b.second b.tags b.lifts b.reads run ((b.eval D₀ J₀).mp anchor).2 (by
      intro j ji g
      have ne : j ≠ i := fun e => noSelfMem H i (e ▸ ji)
      exact (ch.2 j g).trans
        ⟨fun t => (t.2.resolve_left fun p => ne p.1).2,fun v => ⟨ha.1 i ia j ji,.inr ⟨ne,v⟩⟩⟩)
  obtain ⟨R,pr,_,st⟩ := run.2 i f ia if'
  obtain ⟨T,pt⟩ := pastExists H J₀ i
  exact ⟨before,T,pt,(pastEqualityFromValues H pr pt before) ▸ st⟩

end IU4102.Native
