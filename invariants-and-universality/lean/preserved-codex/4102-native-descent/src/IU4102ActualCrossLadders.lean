import IU4102CanonicalLadderPlan
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem actualCanonicalLadderPlan (H : ZF V) {w a i L L' C' E' Q' I z : V}
    (hw : omega w) (ha : ord a) (ia : le i a) (li : lim i)
    (old : ladder w a L) (new : ladder w a L') (tw' : tower w a L' C' E' Q')
    (zw : z ∈ w) (zz : void z) (gI : graph I (fun r => le r a) (el w)) (iI : inj I) :
    ∃ G, CoordinateHighMap i L L' G ∧
      ∀ G', CanonicalLadderPlan w L L' i I z G' ↔ G' = G := by
  obtain ⟨D,_,ds⟩ := ladderInternalDomain H hw (leOrd ha ia) old ia li
  obtain ⟨D',_,dt⟩ := ladderInternalDomain H hw (leOrd ha ia) new ia li
  obtain ⟨_,zi,_,di,_⟩ := ladderDomainProperties H hw ha old ia li zw zz ds
  obtain ⟨od',_,zd',_,later⟩ := ladderDomainProperties H hw ha new ia li zw zz dt
  obtain ⟨S,gS,eS⟩ := restrictGraph H gI ⟨D,fun _ => Iff.rfl⟩
    (fun k kd => .inl (subOfLe ha ia k (di k kd))) (fun _ _ _ v => (typed gI v).2)
  have iS : inj S := fun k l n kn ln => iI k l n ((eS k n).mp kn).2 ((eS l n).mp ln).2
  obtain ⟨M,m⟩ := actualRankRequestMap H old zi ds gS iS
  obtain ⟨K,k⟩ := actualCanonicalRungRoute H hw ha ia li new tw' od' dt later m.1 zd'
  obtain ⟨G,gG,eG⟩ := chain H gS k.1
  have iK := canonicalRungRouteInj H hw k
  have os : el D = LadderDomain L i := funext fun r => propext (ds r)
  have ot : el D' = LadderDomain L' i := funext fun r => propext (dt r)
  have core : CoordinateHighMap i L L' G := by
    refine ⟨ot ▸ os ▸ gG,?_,?_⟩
    · intro l l' n ln l'n
      obtain ⟨j,lj,jn⟩ := (eG l n).mp ln
      obtain ⟨j',lj',jn'⟩ := (eG l' n).mp l'n
      exact iS l l' j lj ((iK j' j n jn' jn) ▸ lj')
    · intro l n r ln lr
      obtain ⟨j,lj,jn⟩ := (eG l n).mp ln
      have jr := (m.2 j r).mpr ⟨(typed gS lj).2,.inl ⟨l,lj,lr⟩⟩
      exact canonicalRungRouteHigh k jn jr
  have canon : CanonicalLadderPlan w L L' i I z G :=
    ⟨D,D',S,M,K,ds,dt,⟨gS,eS⟩,m,k,gG,eG⟩
  refine ⟨G,core,fun G' => ⟨?_,fun e => e.symm ▸ canon⟩⟩
  intro q
  exact canonicalPlanUnique H hw (fun X d => (ladderDomainProperties H hw ha new ia li zw zz d).1) q canon

/-- Actual simultaneous *ordinal-only* coordinate plan for all
limits of the given two towers, including their top. No previous
rank comparison, raw-diagram map, or canonization is supplied. -/
theorem actualCoordinatePlanBank (H : ZF V) {w a L L' C' E' Q' : V}
    (hw : omega w) (ha : ord a) (old : ladder w a L) (new : ladder w a L')
    (tw' : tower w a L' C' E' Q') (cnt : emb (el a) (el w)) :
    ∃ Plan, CoordinatePlanBank a L L' Plan := by
  obtain ⟨z,zw,zz⟩ := hw.1.1
  obtain ⟨I,gI,ii⟩ := actualClosedOrdinalNames H hw zw zz cnt
  obtain ⟨b,sb⟩ := adjunction H a a
  obtain ⟨D,eD⟩ := sep H b (lim : V → Prop) (limF 0) (fun _ => a)
    (by intros; simp only [limS,push])
  have ed (i : V) : i ∈ D ↔ le i a ∧ lim i := (eD i).trans (and_congr_left fun _ => sb i)
  have correct (i : V) (ia : le i a) (li : lim i) :=
    actualCanonicalLadderPlan H hw ha ia li old new tw' zw zz gI ii
  obtain ⟨Plan,gP,eP⟩ := makeGraph H ⟨D,ed⟩ (fun i G => CanonicalLadderPlan w L L' i I z G)
    (ex (both (pairF 1 2 0) (canonicalLadderPlanF 3 4 5 2 6 7 0)))
    (push w (push L (push L' (push I fun _ => z))))
    (by intros; simp only [exS,andS,pairS,canonicalLadderPlanS,push])
    (fun _ _ _ _ => trivial)
    (by rintro i ⟨ia,li⟩; obtain ⟨G,_,e⟩ := correct i ia li; exact ⟨G,e⟩)
  refine ⟨Plan,gP,?_⟩
  intro i G iG
  obtain ⟨⟨ia,li⟩,cg⟩ := (eP i G).mp iG
  obtain ⟨G',hG',e⟩ := correct i ia li
  exact ((e G).mp cg).symm ▸ hG'

/-- In normalized ZF, all choices of the cofinal/identity ladder
give the same injection-order quotient ranks. The diagrams can
therefore use the separated ladder without changing any rank
cardinal in the original statement. -/
theorem actualCrossLadderRows (H : ZF V) {w a L C E Q L' C' E' Q' : V}
    (hw : omega w) (ha : ord a) (old : ladder w a L) (new : ladder w a L')
    (t : tower w a L C E Q) (t' : tower w a L' C' E' Q') (cnt : emb (el a) (el w)) :
    ∀ i, le i a → emb (row Q i) (row Q' i) ∧ emb (row Q' i) (row Q i) := by
  obtain ⟨A,gA,tA⟩ := occupiedBank H hw ha new t'
  obtain ⟨A',gA',tA'⟩ := occupiedBank H hw ha old t
  obtain ⟨Plan,p⟩ := actualCoordinatePlanBank H hw ha old new t' cnt
  obtain ⟨Plan',p'⟩ := actualCoordinatePlanBank H hw ha new old t cnt
  exact fun i ia => ⟨crossedOrdinalQuotients H hw ha old new t t' gA tA p i ia,
    crossedOrdinalQuotients H hw ha new old t' t gA' tA' p' i ia⟩

end IU4102.Native
