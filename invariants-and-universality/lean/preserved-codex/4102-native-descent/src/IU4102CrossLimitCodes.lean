import IU4102LadderComparison
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def CrossLimitDigit (w a L L' A F G x l z : V) : Prop :=
  ∃ s, rel L' a l s ∧
    (((¬ ∃ k, val G k l) ∧ val A s z) ∨
      ∃ k r t u y, val G k l ∧ rel L a k r ∧ val x k t ∧ val F r u ∧
        val u t y ∧ LiftOutput w L' A r y s z)

def crossLimitDigitF (w a L L' A F G x l z : Nat) : IU4102.F :=
  ex <| both (relF (L'+1) (a+1) (l+1) 0) <|
     alt (both (.imp (ex (valF (G+2) 0 (l+2))) .bot) (valF (A+1) 0 (z+1))) <|
      ex <| ex <| ex <| ex <| ex <| both (valF (G+6) 4 (l+6)) <|
        both (relF (L+6) (a+6) 4 3) <| both (valF (x+6) 4 2) <|
          both (valF (F+6) 3 1) <| both (valF 1 2 0) (liftOutputF (w+6) (L'+6) (A+6) 3 0 5 (z+6))

theorem crossLimitDigitS (s : Nat → V) (w a L L' A F G x l z : Nat) :
    sat (crossLimitDigitF w a L L' A F G x l z) s ↔ CrossLimitDigit
      (s w) (s a) (s L) (s L') (s A) (s F) (s G) (s x) (s l) (s z) := by
  simp only [crossLimitDigitF,CrossLimitDigit,exS,andS,relS,orS,valS,sat,liftOutputS,push,Not]

def CrossLimitCode (w a L L' A F G x h : V) : Prop :=
  fam h (LadderDomain L' a) ∧
    ∀ l z, val h l z ↔ LadderDomain L' a l ∧ CrossLimitDigit w a L L' A F G x l z

def crossLimitFamF (L i f : Nat) : F :=
  both (.all (.imp (.mem 0 (f+1)) (ex (ex
    (both (ladderDomainF (L+3) (i+3) 1) (pairF 2 1 0))))))
    (.all (.imp (ladderDomainF (L+1) (i+1) 0) (totalF (f+1) 0)))

theorem crossLimitFamS (s : Nat → V) (L i f : Nat) :
    sat (crossLimitFamF L i f) s ↔ fam (s f) (LadderDomain (s L) (s i)) := by
  simp only [crossLimitFamF,fam,graph,sat,andS,exS,ladderDomainS,pairS,totalS,push,true_and]

def crossLimitCodeF (w a L L' A F G x h : Nat) : IU4102.F :=
  both (crossLimitFamF L' a h) <| .all <| .all <| iffF (valF (h+2) 1 0)
    (both (ladderDomainF (L'+2) (a+2) 1) (crossLimitDigitF (w+2) (a+2) (L+2) (L'+2)
      (A+2) (F+2) (G+2) (x+2) 1 0))

theorem crossLimitCodeS (s : Nat → V) (w a L L' A F G x h : Nat) :
    sat (crossLimitCodeF w a L L' A F G x h) s ↔ CrossLimitCode
      (s w) (s a) (s L) (s L') (s A) (s F) (s G) (s x) (s h) := by
  simp only [crossLimitCodeF,CrossLimitCode,andS,crossLimitFamS,sat,iffS,valS,ladderDomainS,crossLimitDigitS,push]

structure BelowCrossMaps (a C E C' E' F : V) : Prop where
  family : fam F (el a)
  types : ∀ r u, val F r u → graph u (row C r) (row C' r)
  exactRead : ∀ r u x y x' y', val F r u → val u x x' → val u y y' →
    (rel E' r x' y' ↔ rel E r x y)

structure CoordinateHighMap (a L L' G : V) : Prop where
  graph : graph G (LadderDomain L a) (LadderDomain L' a)
  inj : inj G
  high : ∀ k l r, val G k l → rel L a k r → ∃ s, rel L' a l s ∧ le r s

theorem crossLimitDigitTotal (H : ZF V)
    {w a i L L' C E Q C' E' Q' A F G x l : V}
    (hw : omega w) (ha : ord a) (ia : le i a) (li : lim i)
    (old : ladder w a L) (new : ladder w a L') (ho : tower w a L C E Q) (ht : tower w a L' C' E' Q')
    (gA : fam A (fun r => le r a)) (tA : ∀ r z, val A r z → row C' r z)
    (mapsF' : BelowCrossMaps i C E C' E' F) (gG : CoordinateHighMap i L L' G)
    (cx : row C i x) (ld : LadderDomain L' i l) :
    ∃ s z, rel L' i l s ∧ row C' s z ∧ ∀ v, CrossLimitDigit w i L L' A F G x l v ↔ v = z := by
  obtain ⟨s,ls⟩ := ld
  have sa : le s a := .inl (subOfLe ha ia s (ladderRankBelow new ls))
  by_cases active : ∃ k, val G k l
  · obtain ⟨k,kl⟩ := active
    obtain ⟨r,kr⟩ := (typed gG.graph kl).1
    have ra := ladderRankBelow old kr
    obtain ⟨s',ls',rs⟩ := gG.high k l r kl kr
    have eq := ladderRankUnique new ls' ls
    subst s'
    obtain ⟨t,kt⟩ := total ((limitDiagramRow ho ia li x).mp cx).1 ⟨r,kr⟩
    have ct := ((limitDiagramRow ho ia li x).mp cx).2 k r t kr kt
    obtain ⟨u,ru⟩ := total mapsF'.family ra
    obtain ⟨y,ty⟩ := total (mapsF'.types r u ru) ct
    obtain ⟨z,ez⟩ := liftOutputUnique (b := r) (x := y) H hw ha new gA sa
    have zy := (ez z).mpr rfl
    have cy := (typed (mapsF'.types r u ru) ty).2
    have cz := (liftOutputCorrect H hw ha new ht gA tA rs sa cy cy zy zy).1
    refine ⟨s,z,ls,cz,fun v => ⟨?_,fun e => ⟨s,ls,.inr ⟨k,r,t,u,y,kl,kr,kt,ru,ty,(ez v).mpr e⟩⟩⟩⟩
    rintro ⟨s',ls',⟨no,_⟩|⟨k',r',t',u',y',kl',kr',kt',ru',ty',vz⟩⟩
    · exact (no ⟨k,kl⟩).elim
    · have ee := gG.inj k' k l kl' kl
      subst k'
      have e₁ := ladderRankUnique new ls' ls
      have e₂ := ladderRankUnique old kr' kr
      have e₃ := unique ((limitDiagramRow ho ia li x).mp cx).1 kt' kt
      subst s'; subst r'; subst t'
      have e₄ := unique mapsF'.family ru' ru
      subst u'
      have e₅ := unique (mapsF'.types r u ru) ty' ty
      subst y'
      exact (ez v).mp vz
  · obtain ⟨z,sz⟩ := total gA sa
    refine ⟨s,z,ls,tA s z sz,fun v => ⟨?_,fun e => ⟨s,ls,.inl ⟨active,e.symm ▸ sz⟩⟩⟩⟩
    rintro ⟨s',ls',⟨_,s'v⟩|⟨k,_,_,_,_,kl,_,_,_,_,_⟩⟩
    · exact unique gA ((ladderRankUnique new ls' ls) ▸ s'v) sz
    · exact (active ⟨k,kl⟩).elim

/-- The actual forward limit step for two different permitted
ladders. Only earlier-rank maps are supplied. Unused target rungs
use the unchanged target tower's distinguished code. -/
theorem actualCrossLimitCode (H : ZF V)
    {w a i L L' C E Q C' E' Q' A F G x : V}
    (hw : omega w) (ha : ord a) (ia : le i a) (li : lim i)
    (old : ladder w a L) (new : ladder w a L') (ho : tower w a L C E Q) (ht : tower w a L' C' E' Q')
    (gA : fam A (fun r => le r a)) (tA : ∀ r z, val A r z → row C' r z)
    (mapsF' : BelowCrossMaps i C E C' E' F) (gG : CoordinateHighMap i L L' G)
    (cx : row C i x) :
    ∃ h, row C' i h ∧ ∀ h', CrossLimitCode w i L L' A F G x h' ↔ h' = h := by
  obtain ⟨D,_,dom⟩ := ladderInternalDomain H hw (leOrd ha ia) new ia li
  have key (l : V) (ld : LadderDomain L' i l) :=
    crossLimitDigitTotal H hw ha ia li old new ho ht gA tA mapsF' gG cx ld
  obtain ⟨h,gh,eh⟩ := makeGraph H ⟨D,dom⟩ (CrossLimitDigit w i L L' A F G x)
    (ex (both (pairF 1 2 0) (crossLimitDigitF 3 4 5 6 7 8 9 10 2 0)))
    (push w (push i (push L (push L' (push A (push F (push G fun _ => x)))))))
    (by intros; simp only [exS,andS,pairS,crossLimitDigitS,push])
    (fun _ _ _ _ => trivial) (by intro l ld; obtain ⟨_,v,_,_,e⟩ := key l ld; exact ⟨v,e⟩)
  refine ⟨h,(limitDiagramRow ht ia li h).mpr ⟨gh,?_⟩,
    fun h' => ⟨fun ⟨g',e'⟩ => graphValUnique H g' gh (fun k v => (e' k v).trans (eh k v).symm),
      fun e => e.symm ▸ ⟨gh,eh⟩⟩⟩
  intro l s z ls lz
  obtain ⟨r,v,lr,cv,e⟩ := key l ⟨s,ls⟩
  exact (ladderRankUnique new lr ls) ▸ ((e z).mp ((eh l z).mp lz).2).symm ▸ cv

end IU4102.Native
