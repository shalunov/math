import IU4102TupleKernel
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def RankArgument (w L A I J j p u : V) : Prop :=
  ∃ r x t y, pair p r x ∧ val I r t ∧ LiftOutput w L A r x j y ∧ TaggedField J j t y u

def rankArgumentF (w L A I J j p u : Nat) : F :=
  ex <| ex <| ex <| ex <| both (pairF (p+4) 3 2) <| both (valF (I+4) 3 1) <|
    both (liftOutputF (w+4) (L+4) (A+4) 3 2 (j+4) 0) (taggedFieldF (J+4) (j+4) 1 0 (u+4))

theorem rankArgumentS (s : Nat → V) (w L A I J j p u : Nat) :
    sat (rankArgumentF w L A I J j p u) s ↔ RankArgument
      (s w) (s L) (s A) (s I) (s J) (s j) (s p) (s u) := by
  simp only [rankArgumentF,RankArgument,exS,andS,pairS,valS,liftOutputS,taggedFieldS,push]

theorem rankArgumentExists (H : ZF V) {w a L C E Q A I J j p : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ja : le j a) (hA : fam A (fun r => le r a)) (typeA : ∀ r x, val A r x → row C r x)
    (hI : graph I (fun r => le r a) (el w)) (tag : NumberedTagReadout w C E j J)
    (hp : RankedCode C j p) :
    ∃ u, row C j u ∧ ∀ v, RankArgument w L A I J j p v ↔ v = u := by
  obtain ⟨r,x,rj,rx,px⟩ := hp
  obtain ⟨t,rt⟩ := total hI (leTrans ha rj ja)
  obtain ⟨y,ey⟩ := liftOutputUnique (b := r) (x := x) H hw ha lad hA ja
  have ly := (ey y).mpr rfl
  have cy := (liftOutputCorrect H hw ha lad tw hA typeA rj ja rx rx ly ly).1
  obtain ⟨u,cu,eu⟩ := tag.total t y (typed hI rt).2 cy
  refine ⟨u,cu,fun v => ⟨?_,fun e => ⟨r,x,t,y,px,rt,ly,(eu v).mpr e⟩⟩⟩
  rintro ⟨r',x',t',y',px',rt',ly',vu⟩
  obtain ⟨e,e'⟩ := pairInj px' px
  subst r'; subst x'
  have e := unique hI rt' rt
  have e' := (ey y').mp ly'
  subst t'; subst y'
  exact (eu v).mp vu

theorem rankArgumentExact (H : ZF V) {w a L C E Q A I J j p q u v : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ja : le j a) (hA : fam A (fun r => le r a)) (typeA : ∀ r x, val A r x → row C r x)
    (hI : graph I (fun r => le r a) (el w)) (injI : inj I)
    (tag : NumberedTagReadout w C E j J) (hp : RankedCode C j p) (hq : RankedCode C j q)
    (pu : RankArgument w L A I J j p u) (qv : RankArgument w L A I J j q v) :
    rel E j u v ↔ LayoutEquivalent E p q := by
  obtain ⟨r,x,t,y,px,rt,ly,tu⟩ := pu
  obtain ⟨s,x',t',y',qx,st,ly',tv⟩ := qv
  obtain ⟨r',x₀,rj,cx,px'⟩ := hp
  obtain ⟨s',x₀',sj,cx',qx'⟩ := hq
  obtain ⟨e,e'⟩ := pairInj px' px
  subst r'; subst x₀
  obtain ⟨e,e'⟩ := pairInj qx' qx
  subst s'; subst x₀'
  refine (tag.exactRead t t' y y' u v tu tv).trans ⟨?_,?_⟩
  · rintro ⟨e,yy'⟩
    subst t'
    have e := injI s r t st rt
    subst s
    exact ⟨r,x,x',px,qx,(liftOutputCorrect H hw ha lad tw hA typeA rj ja cx cx' ly ly').2.2.mp yy'⟩
  · rintro ⟨k,a',b',pa,qb,ab⟩
    obtain ⟨e,e'⟩ := pairInj pa px
    subst k; subst a'
    obtain ⟨e,e'⟩ := pairInj qb qx
    subst s; subst b'
    exact ⟨unique hI rt st,(liftOutputCorrect H hw ha lad tw hA typeA rj ja cx cx' ly ly').2.2.mpr ab⟩

def RankedArgumentAt (w L A I J j S k u : V) : Prop :=
  ∃ p, val S k p ∧ RankArgument w L A I J j p u

def rankedArgumentAtF (w L A I J j S k u : Nat) : F :=
  ex (both (valF (S+1) (k+1) 0) (rankArgumentF (w+1) (L+1) (A+1) (I+1) (J+1) (j+1) 0 (u+1)))

theorem rankedArgumentAtS (s : Nat → V) (w L A I J j S k u : Nat) :
    sat (rankedArgumentAtF w L A I J j S k u) s ↔ RankedArgumentAt
      (s w) (s L) (s A) (s I) (s J) (s j) (s S) (s k) (s u) := by
  simp only [rankedArgumentAtF,RankedArgumentAt,exS,andS,valS,rankArgumentS,push]

/-- Simultaneously transforms genuinely rank-tagged arguments into
the common predecessor code space. The actual earlier-rank labels
survive uniform lift even when values at different ranks coincide
after forgetting their labels. -/
theorem actualRankedArgumentGraph (H : ZF V) {w a L C E Q A I J j S : V} {Dom : V → Prop}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ja : le j a) (hA : fam A (fun r => le r a)) (typeA : ∀ r x, val A r x → row C r x)
    (hI : graph I (fun r => le r a) (el w)) (tag : NumberedTagReadout w C E j J)
    (gS : graph S Dom (RankedCode C j)) :
    ∃ T, graph T Dom (row C j) ∧ ∀ k u, val T k u ↔ Dom k ∧ RankedArgumentAt w L A I J j S k u := by
  refine makeGraph H (graphDomain H gS) (RankedArgumentAt w L A I J j S)
    (ex (both (pairF 1 2 0) (rankedArgumentAtF 3 4 5 6 7 8 9 2 0)))
    (push w (push L (push A (push I (push J (push j fun _ => S))))))
    (by intros; simp only [exS,andS,pairS,rankedArgumentAtS,push]) ?_ ?_
  · rintro k u _ ⟨p,kp,pu⟩
    obtain ⟨v,cv,ev⟩ := rankArgumentExists H hw ha lad tw ja hA typeA hI tag (typed gS kp).2
    exact ((ev u).mp pu).symm ▸ cv
  · intro k kd
    obtain ⟨p,kp⟩ := total gS kd
    obtain ⟨u,_,eu⟩ := rankArgumentExists H hw ha lad tw ja hA typeA hI tag (typed gS kp).2
    refine ⟨u,fun v => ⟨?_,fun e => ⟨p,kp,(eu v).mpr e⟩⟩⟩
    rintro ⟨q,kq,qv⟩
    have e := unique gS kq kp
    subst q
    exact (eu v).mp qv

end IU4102.Native
