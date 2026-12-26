import IU4102FreshLadderRun
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def TripleSucc (x y : V) : Prop := ∃ p q, succ x p ∧ succ p q ∧ succ q y

def tripleSuccF (x y : Nat) : F :=
  ex (ex (both (succF (x+2) 1) (both (succF 1 0) (succF 0 (y+2)))))

theorem tripleSuccS (s : Nat → V) (x y : Nat) :
    sat (tripleSuccF x y) s ↔ TripleSucc (s x) (s y) := by
  simp only [tripleSuccF,TripleSucc,exS,andS,succS,push]

theorem succStaysInLimit (H : ZF V) {t x y : V}
    (ot : ord t) (lt : lim t) (xt : x ∈ t) (s : succ x y) : y ∈ t := by
  rcases compareOrd H (succOrd (ordMember ot xt) s) ot with (e|e)|e
  · exact e
  · exact (lt.2 ⟨x,e ▸ s⟩).elim
  · rcases (s t).mp e with u|u
    · exact (asymm H u xt).elim
    · exact (noSelfMem H t (u ▸ xt)).elim

theorem tripleStaysInLimit (H : ZF V) {t x y : V}
    (ot : ord t) (lt : lim t) (xt : x ∈ t) (s : TripleSucc x y) : y ∈ t := by
  obtain ⟨p,q,sp,sq,sy⟩ := s
  exact succStaysInLimit H ot lt (succStaysInLimit H ot lt (succStaysInLimit H ot lt xt sp) sq) sy

theorem tripleAbove {t x y : V} (ot : ord t) (yt : y ∈ t) (h : TripleSucc x y) : x ∈ y := by
  obtain ⟨p,q,sp,sq,sy⟩ := h
  have qy := (sy q).mpr (.inr rfl)
  have oy := ordMember ot yt
  have pq := (sq p).mpr (.inr rfl)
  have py := oy.1 q qy p pq
  exact oy.1 p py x ((sp x).mpr (.inr rfl))

theorem tripleExists (H : ZF V) {t x : V} (ot : ord t) (lt : lim t) (xt : x ∈ t) :
    ∃ y, y ∈ t ∧ ∀ z, TripleSucc x z ↔ z = y := by
  obtain ⟨p,sp⟩ := adjunction H x x
  obtain ⟨q,sq⟩ := adjunction H p p
  obtain ⟨y,sy⟩ := adjunction H q q
  have h : TripleSucc x y := ⟨p,q,sp,sq,sy⟩
  refine ⟨y,tripleStaysInLimit H ot lt xt h,fun z => ⟨?_,fun e => e.symm ▸ h⟩⟩
  rintro ⟨p',q',sp',sq',sz⟩
  have e := succEq H sp' sp
  subst p'
  have e := succEq H sq' sq
  subst q'
  exact succEq H sz sy

def TripleStage (b n R y : V) : Prop :=
  (void n ∧ y = b) ∨ ∃ k x, succ k n ∧ val R k x ∧ TripleSucc x y

def tripleStageF (b n R y : Nat) : F :=
  alt (both (voidF n) (.eq y b)) (ex (ex (both (succF 1 (n+2))
    (both (valF (R+2) 1 0) (tripleSuccF 0 (y+2))))))

theorem tripleStageS (s : Nat → V) (b n R y : Nat) :
    sat (tripleStageF b n R y) s ↔ TripleStage (s b) (s n) (s R) (s y) := by
  simp only [tripleStageF,TripleStage,orS,andS,voidS,sat,exS,succS,valS,tripleSuccS,push]

def TripleRun (w t z b F' : V) : Prop :=
  maps F' w t ∧ val F' z b ∧ ∀ n k x y, succ n k → val F' n x → val F' k y → TripleSucc x y

def tripleRunF (w t z b F' : Nat) : F :=
  both (mapsF F' w t) <| both (valF F' z b) <|
    .all <| .all <| .all <| .all <| .imp (succF 3 2) <|
    .imp (valF (F'+4) 3 1) <| .imp (valF (F'+4) 2 0) (tripleSuccF 1 0)

theorem tripleRunS (s : Nat → V) (w t z b F' : Nat) :
    sat (tripleRunF w t z b F') s ↔ TripleRun (s w) (s t) (s z) (s b) (s F') := by
  simp only [tripleRunF,TripleRun,andS,mapsS,valS,sat,succS,tripleSuccS,push]

theorem tripleRunExists (H : ZF V) {w t z b : V} (hw : omega w) (ot : ord t)
    (lt : lim t) (zw : z ∈ w) (zz : void z) (bt : b ∈ t) :
    ∃ F', TripleRun w t z b F' := by
  have ow := omegaOrd H hw
  have fn : stepFn (TripleStage b) w t := by
    intro n nw R hR
    rcases natCases H hw n nw with vz|⟨k,_,sk⟩
    · refine ⟨b,bt,fun y _ => ⟨?_,fun eq => .inl ⟨vz,eq⟩⟩⟩
      rintro (⟨_,e⟩|⟨j,_,sj,_,_⟩)
      · exact e
      · exact (vz j ((sj j).mpr (.inr rfl))).elim
    · obtain ⟨x,kx⟩ := total hR ((sk k).mpr (.inr rfl))
      obtain ⟨y,yt,ey⟩ := tripleExists H ot lt (typed hR kx).2
      refine ⟨y,yt,fun y' _ => ⟨?_,fun e => .inr ⟨k,x,sk,kx,(ey y').mpr e⟩⟩⟩
      rintro (⟨n0,_⟩|⟨j,x',sj,jx,xY⟩)
      · exact (n0 k ((sk k).mpr (.inr rfl))).elim
      · have e := succUniq H sj sk
        subst j
        exact (ey y').mp ((unique hR jx kx) ▸ xY)
  obtain ⟨F',hf,rec⟩ := play H ow _ (tripleStageF 3 2 1 0) (fun _ => b)
    (by intros; simp only [tripleStageS,push]) fn
  refine ⟨F',hf,?_,?_⟩
  · obtain ⟨y,zy⟩ := total hf zw
    obtain ⟨R,r⟩ := pastExists H F' z
    rcases rec z zw R r y zy with ⟨_,e⟩|⟨k,_,sk,_,_⟩
    · exact e ▸ zy
    · exact (zz k ((sk k).mpr (.inr rfl))).elim
  · intro n k x y s nx ky
    obtain ⟨R,r⟩ := pastExists H F' k
    rcases rec k (typed hf ky).1 R r y ky with ⟨zk,_⟩|⟨j,u,sj,ju,dy⟩
    · exact (zk n ((s n).mpr (.inr rfl))).elim
    · have jn := succUniq H sj s
      subst j
      exact (unique hf ((valPast r).mp ju).2 nx) ▸ dy

/-- Literal positive multiple-of-three finite tail: perform one or more
three-successor steps from an actual zero or nonzero limit ordinal. -/
def TripleRank (w a z y : V) : Prop :=
  ∃ t b f n, le t a ∧ lim t ∧ (void b ∨ lim b) ∧ n ∈ w ∧ n ≠ z ∧
    TripleRun w t z b f ∧ val f n y

def tripleRankF (w a z y : Nat) : F :=
  ex <| ex <| ex <| ex <| both (alt (.mem 3 (a+4)) (.eq 3 (a+4))) <|
    both (limF 3) <| both (alt (voidF 2) (limF 2)) <| both (.mem 0 (w+4)) <|
    both (.imp (.eq 0 (z+4)) .bot) <| both (tripleRunF (w+4) 3 (z+4) 2 1)
      (valF 1 0 (y+4))

theorem tripleRankS (s : Nat → V) (w a z y : Nat) :
    sat (tripleRankF w a z y) s ↔ TripleRank (s w) (s a) (s z) (s y) := by
  simp only [tripleRankF,TripleRank,exS,andS,orS,sat,limS,voidS,tripleRunS,valS,push,le,Ne,Not]

theorem tripleRankAtBase (H : ZF V) {w a z t b : V} (hw : omega w) (ha : ord a)
    (zw : z ∈ w) (zz : void z) (ta : le t a) (lt : lim t)
    (bt : b ∈ t) (shape : void b ∨ lim b) :
    ∃ y, y ∈ t ∧ b ∈ y ∧ TripleRank w a z y := by
  have ot := leOrd ha ta
  obtain ⟨F',hf⟩ := tripleRunExists H hw ot lt zw zz bt
  obtain ⟨n,nw,zs⟩ := hw.1.2 z zw
  obtain ⟨y,ny⟩ := total hf.1 nw
  have yt := (typed hf.1 ny).2
  exact ⟨y,yt,tripleAbove ot yt (hf.2.2 z n b y zs hf.2.1 ny),
    t,b,F',n,ta,lt,shape,nw,(fun e => zz z (e ▸ (zs z).mpr (.inr rfl))),hf,ny⟩

theorem tripleRankNext (H : ZF V) {w a z t x : V} (hw : omega w)
    (ot : ord t) (lt : lim t) (zz : void z) (xt : x ∈ t) (trp : TripleRank w a z x) :
    ∃ y, y ∈ t ∧ x ∈ y ∧ TripleRank w a z y := by
  obtain ⟨s,b,f,n,sa,ls,bs,nw,_,hf,nx⟩ := trp
  obtain ⟨m,mw,sn⟩ := hw.1.2 n nw
  obtain ⟨y,my⟩ := total hf.1 mw
  have step := hf.2.2 n m x y sn nx my
  have yt := tripleStaysInLimit H ot lt xt step
  exact ⟨y,yt,tripleAbove ot yt step,s,b,f,m,sa,ls,bs,mw,
    fun e => zz n (e ▸ (sn n).mpr (.inr rfl)),hf,my⟩

/-- The actual allowable rank set is cofinal in each limit at or below a.
A first counterexample would be zero, a limit (start a walk), or a
successor of a previously handled point (extend the same physical walk). -/
theorem tripleRanksUnbounded (H : ZF V) {w a z t : V} (hw : omega w) (ha : ord a)
    (zw : z ∈ w) (zz : void z) (ta : le t a) (lt : lim t) :
    ∀ x, x ∈ t → ∃ y, y ∈ t ∧ TripleRank w a z y ∧ x ∈ y := by
  have ot := leOrd ha ta
  let good := fun x : V => ∃ y, y ∈ t ∧ TripleRank w a z y ∧ x ∈ y
  obtain ⟨B,eb⟩ := sep H t (fun x => ¬ good x)
    (.imp (ex (both (.mem 0 2) (both (tripleRankF 3 4 5 0) (.mem 1 0)))) .bot)
    (push t (push w (push a fun _ => z)))
    (by intro; simp only [good,sat,exS,andS,tripleRankS,push,Not])
  have g : void B := by
    apply Classical.byContradiction
    intro h
    obtain ⟨x,xb,min'⟩ := H.2.1 B h
    obtain ⟨xt,no⟩ := (eb x).mp xb
    have start (sh : void x ∨ lim x) : good x := by
      obtain ⟨y,yt,xy,z⟩ := tripleRankAtBase H hw ha zw zz ta lt xt sh
      exact ⟨y,yt,z,xy⟩
    apply no
    by_cases zx : void x
    · exact start (.inl zx)
    by_cases sx : ∃ k, succ k x
    · obtain ⟨k,sk⟩ := sx
      have kx := (sk k).mpr (.inr rfl)
      have kt := ot.1 x xt k kx
      have old : good k := Classical.byContradiction fun o => min' k kx ((eb k).mpr ⟨kt,o⟩)
      obtain ⟨y,yt,y3,ky⟩ := old
      rcases compareOrd H (ordMember ot yt) (ordMember ot xt) with (u|u)|u
      · rcases (sk y).mp u with u|u
        · exact (asymm H u ky).elim
        · exact (noSelfMem H k (u ▸ ky)).elim
      · have x3 : TripleRank w a z x := u ▸ y3
        obtain ⟨v,vt,xv,v3⟩ := tripleRankNext H hw ot lt zz xt x3
        exact ⟨v,vt,v3,xv⟩
      · exact ⟨y,yt,y3,u⟩
    · exact start (.inr ⟨zx,sx⟩)
  exact fun x xt => Classical.byContradiction fun n => g x ((eb x).mpr ⟨xt,n⟩)

end IU4102.Native
