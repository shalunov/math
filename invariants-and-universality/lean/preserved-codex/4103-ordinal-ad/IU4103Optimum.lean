import IU4103Candidates
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}

variable {A L X E : V}

theorem candidates (H : ZF V) (hw : omega w) (oa : ord a) (ta : le t a)
    (tower' : tower w a L X E Q) (mo : rowMono Q a) (hr : rules R θ) (c : capList w θ a C)
    (p : prior w a θ R Q A t)
    (he : graph e (el a) (el w)) (ei : ∀ x y i, val e x i → val e y i → x = y)
    (sched : schedule w a θ R Q l) :
    ∃ j, solved Q a θ R C t j ∧ recipe w a θ R Q e l A t C j := by
  by_cases z : void t
  · exact nullStage H oa tower' hr z C e l A
  by_cases s : ∃ b, succ b t
  · obtain ⟨b,s⟩ := s
    exact successorCandidate H oa ta mo hr c p s e l
  · exact limitCandidate H hw oa ta mo hr c p ⟨z,s⟩ he ei sched

theorem optimalTable (H : ZF V) (hw : omega w) (oa : ord a)
    (ac : emb (el a) (el w)) (tower' : tower w a L X E Q) (mo : rowMono Q a)
    (hr : rules R θ) (hc : countablyManyNoMaxTargets w Q a R) :
    ∃ A, validStage w a θ R Q A a := by
  obtain ⟨e,he,ei⟩ := ac
  obtain ⟨l,sched⟩ := makeSchedule H hw hr hc
  obtain ⟨A,tab⟩ := buildTable H oa w θ R Q e l
  refine ⟨A,stageInduction H oa ?_⟩
  intro t ta p C c
  obtain ⟨j,s,r⟩ := candidates H hw oa ta tower' mo hr c p he ei sched
  refine ⟨j,s,fun k => (tab t C k ta c).trans ?_⟩
  constructor
  · exact fun ⟨g,q⟩ => recipeUnique H (ordLe oa ta) c p g s.1.1.1 q r
  · rintro rfl
    exact ⟨s.1.1.1,r⟩

/-- Only ordinal cuts can be endpoints in the printed ordinal interval. -/
def coversOrd (Q a θ R j : V) := ∀ q U, ord q → endpoint a q → sub U θ →
  (∃ k v, adm Q a θ R k ∧ sup k U v ∧ sub q v) →
  ∀ u, sup j U u → sub q u

theorem optimalVector (H : ZF V) (hw : omega w) (oa : ord a)
    (ac : emb (el a) (el w)) (tower' : tower w a L X E Q) (mo : rowMono Q a)
    (hr : rules R θ) (hc : countablyManyNoMaxTargets w Q a R) :
    ∃ j, adm Q a θ R j ∧ coversOrd Q a θ R j := by
  obtain ⟨_,s⟩ := optimalTable H hw oa ac tower' mo hr hc
  obtain ⟨z,zw,vz⟩ := hw.1.1
  obtain ⟨j,h,_⟩ := s z (emptyCaps vz zw)
  refine ⟨j,h.1.1,?_⟩
  rintro q U oq eq hu ⟨k,v,ad,sup',subq⟩
  have no : obeysCaps z k := by
    rintro _ _ ⟨p,hp,_⟩
    exact (vz p hp).elim
  exact h.2 q U oq (subTrans subq (subSup oa ad.1 sup')) eq hu ⟨k,v,ad,no,sup',subq⟩

theorem leastOrdinalCost (H : ZF V) (oa : ord a)
    (hj : adm Q a θ R j) (hc : coversOrd Q a θ R j) (hU : sub U θ)
    (s : sup j U u') (l : tail u' a d) :
    cost Q a θ R U d ∧ ∀ e, cost Q a θ R U e → le d e := by
  refine ⟨⟨j,u',hj,s,l⟩,?_⟩
  rintro e ⟨k,v,hk,t,p⟩
  obtain ⟨q,oq,eq,b,r⟩ := beforeCut H (ordSup oa hk.1 t) p
  exact tailAntitone H (hc q U oq eq hU ⟨k,v,hk,t,b⟩ u' s) l r

theorem simultaneousMinimum (H : ZF V) (hw : omega w) (oa : ord a)
    (ac : emb (el a) (el w)) (tower' : tower w a L X E Q) (mo : rowMono Q a)
    (hr : rules R θ) (hc : countablyManyNoMaxTargets w Q a R) :
    ∃ j, adm Q a θ R j ∧ ∀ U, sub U θ → ∃ u d, sup j U u ∧ tail u a d ∧
      cost Q a θ R U d ∧ ∀ e, cost Q a θ R U e → le d e := by
  obtain ⟨j,hj,c⟩ := optimalVector H hw oa ac tower' mo hr hc
  refine ⟨j,hj,?_⟩
  intro U hU
  obtain ⟨u,s,_⟩ := supExists H oa hj.1 U
  obtain ⟨d,l⟩ := tailExists H u oa
  exact ⟨u,d,s,l,leastOrdinalCost H oa hj c hU s l⟩
end IU4103
