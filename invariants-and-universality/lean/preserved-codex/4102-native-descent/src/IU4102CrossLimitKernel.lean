import IU4102CrossLimitCodes
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem limitValueKernel (H : ZF V) {w a L C E Q i x y : V}
    (tw : tower w a L C E Q) (ia : le i a) (li : lim i) (cx : row C i x) (cy : row C i y) :
    rel E i x y ↔ ∀ k r u v, rel L i k r → val x k u → val y k v → rel E r u v := by
  constructor
  · intro h
    rcases ((relSame H tw ia).mp h).2.2 with ⟨zi,_⟩|⟨r,s,_,_⟩|⟨_,l⟩
    · exact (li.1 zi).elim
    · exact (li.2 ⟨r,s⟩).elim
    · exact l
  · exact fun h => (relSame H tw ia).mpr ⟨cx,cy,.inr (.inr ⟨li,h⟩)⟩

theorem crossLimitDigitOrigin {w a i L L' A F G x l z k r s : V}
    (old : ladder w a L) (new : ladder w a L') (iG : inj G)
    (kl : val G k l) (kr : rel L i k r) (ls : rel L' i l s)
    (d : CrossLimitDigit w i L L' A F G x l z) :
    ∃ t u y, val x k t ∧ val F r u ∧ val u t y ∧ LiftOutput w L' A r y s z := by
  rcases d with ⟨s',ls',⟨no,_⟩|⟨k',r',t,u,y,kl',kr',kt,ru,ty,zy⟩⟩
  · exact (no ⟨k,kl⟩).elim
  · have e := iG k' k l kl' kl
    subst k'
    have e := ladderRankUnique old kr' kr
    have e' := ladderRankUnique new ls' ls
    subst r'; subst s'
    exact ⟨t,u,y,kt,ru,ty,zy⟩

theorem crossLimitDigitDefault {w a i L L' A F G x l z s : V}
    (new : ladder w a L') (ls : rel L' i l s) (blank : ¬ ∃ k, val G k l)
    (d : CrossLimitDigit w i L L' A F G x l z) : val A s z := by
  rcases d with ⟨s',ls',⟨_,sz⟩|⟨k,_,_,_,_,kl,_,_,_,_,_⟩⟩
  · exact (ladderRankUnique new ls' ls) ▸ sz
  · exact (blank ⟨k,kl⟩).elim

/-- A live coordinate of the target row exactly compares its
original source values, through the checked lower-rank code map
and the actual target tower's monotone lift. -/
theorem crossLimitCoordinateKernel (H : ZF V)
    {w a i L L' C E Q C' E' Q' A F G x y l k r s u v t t' : V}
    (hw : omega w) (ha : ord a) (ia : le i a) (li : lim i)
    (old : ladder w a L) (new : ladder w a L') (ho : tower w a L C E Q) (ht : tower w a L' C' E' Q')
    (gA : fam A (fun r => le r a)) (tA : ∀ r z, val A r z → row C' r z)
    (mapsF' : BelowCrossMaps i C E C' E' F) (gG : CoordinateHighMap i L L' G)
    (cx : row C i x) (cy : row C i y) (kl : val G k l)
    (kr : rel L i k r) (ls : rel L' i l s) (kt : val x k t) (kt' : val y k t')
    (u' : CrossLimitDigit w i L L' A F G x l u) (v' : CrossLimitDigit w i L L' A F G y l v) :
    rel E' s u v ↔ rel E r t t' := by
  obtain ⟨t₁,f,x₁,kt₁,rf,tx₁,xu⟩ := crossLimitDigitOrigin old new gG.inj kl kr ls u'
  obtain ⟨t₂,g,y₁,kt₂,rg,ty₁,yv⟩ := crossLimitDigitOrigin old new gG.inj kl kr ls v'
  have et := unique ((limitDiagramRow ho ia li x).mp cx).1 kt₁ kt
  have et' := unique ((limitDiagramRow ho ia li y).mp cy).1 kt₂ kt'
  have ef := unique mapsF'.family rg rf
  subst t₁; subst t₂; subst g
  obtain ⟨v₁,lv,rv⟩ := gG.high k l r kl kr
  have ev := ladderRankUnique new lv ls
  subst v₁
  exact ((liftOutputCorrect H hw ha new ht gA tA rv (.inl (subOfLe ha ia s (ladderRankBelow new ls)))
    (typed (mapsF'.types r f rf) tx₁).2 (typed (mapsF'.types r f rf) ty₁).2 xu yv).2.2).trans
    (mapsF'.exactRead r f t t' x₁ y₁ rf tx₁ ty₁)

/-- Cross-ladder transport at the actual limit rank preserves and
reflects the original whole class, even when the allowed ladders
use different domains (ordinal identity versus ω schedule). -/
theorem actualCrossLimitKernel (H : ZF V)
    {w a i L L' C E Q C' E' Q' A F G x y u v : V}
    (hw : omega w) (ha : ord a) (ia : le i a) (li : lim i)
    (old : ladder w a L) (new : ladder w a L') (ho : tower w a L C E Q) (ht : tower w a L' C' E' Q')
    (gA : fam A (fun r => le r a)) (tA : ∀ r z, val A r z → row C' r z)
    (mapsF' : BelowCrossMaps i C E C' E' F) (gG : CoordinateHighMap i L L' G)
    (cx : row C i x) (cy : row C i y) (cu : row C' i u) (cv : row C' i v)
    (out : CrossLimitCode w i L L' A F G x u) (out' : CrossLimitCode w i L L' A F G y v) :
    rel E' i u v ↔ rel E i x y := by
  refine (limitValueKernel H ht ia li cu cv).trans
    (Iff.trans ?_ (limitValueKernel H ho ia li cx cy).symm)
  constructor
  · intro e k r t t' kr kt kt'
    obtain ⟨l,kl⟩ := total gG.graph ⟨r,kr⟩
    obtain ⟨s,ls⟩ := (typed gG.graph kl).2
    obtain ⟨u',lu⟩ := total out.1 ⟨s,ls⟩
    obtain ⟨v',lv⟩ := total out'.1 ⟨s,ls⟩
    exact (crossLimitCoordinateKernel H hw ha ia li old new ho ht gA tA mapsF' gG cx cy
      kl kr ls kt kt' ((out.2 l u').mp lu).2 ((out'.2 l v').mp lv).2).mp
        (e l s u' v' ls lu lv)
  · intro e l s u' v' ls lu lv
    have cu' := ((out.2 l u').mp lu).2
    have cv' := ((out'.2 l v').mp lv).2
    by_cases active : ∃ k, val G k l
    · obtain ⟨k,kl⟩ := active
      obtain ⟨r,kr⟩ := (typed gG.graph kl).1
      obtain ⟨t,kt⟩ := total ((limitDiagramRow ho ia li x).mp cx).1 ⟨r,kr⟩
      obtain ⟨t',kt'⟩ := total ((limitDiagramRow ho ia li y).mp cy).1 ⟨r,kr⟩
      exact (crossLimitCoordinateKernel H hw ha ia li old new ho ht gA tA mapsF' gG cx cy kl kr ls kt kt' cu' cv').mpr
        (e k r t t' kr kt kt')
    · have e := unique gA (crossLimitDigitDefault new ls active cv') (crossLimitDigitDefault new ls active cu')
      subst v'
      exact (towerEquiv H ht new ha (.inl (subOfLe ha ia s (ladderRankBelow new ls)))).1 u'
        (((limitDiagramRow ht ia li u).mp cu).2 l s u' ls lu)

end IU4102.Native
