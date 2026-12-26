import IU4103Selection
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}

variable {A L E X : V}

theorem nullStage (H : ZF V) (oa : ord a) (tower' : tower w a L X E Q)
    (hr : rules R θ) (null : void t) (C e l A : V) :
    ∃ j, solved Q a θ R C t j ∧ recipe w a θ R Q e l A t C j := by
  obtain ⟨j,g,q,k⟩ := zeroStage H oa tower' hr null
  refine ⟨j,⟨⟨g,boundSup (q θ),k C⟩,?_⟩,.inl ⟨null,?_⟩⟩
  · intro b U _ bt _ _ _ v _ z zb
    exact (null z (bt z zb)).elim
  · intro i hi
    obtain ⟨x,ix⟩ := total g.1 hi
    have xt := subEq H (boundSup (q θ) _ _ hi ix) (fun z h => (null z h).elim)
    exact xt ▸ ix

theorem successorCandidate (H : ZF V) (oa : ord a) (ta : le t a)
    (mo : rowMono Q a) (hr : rules R θ) (c : capList w θ a C)
    (p : prior w a θ R Q A t) (st : succ b t) (e l : V) :
    ∃ j, solved Q a θ R C t j ∧ recipe w a θ R Q e l A t C j := by
  have ot := ordLe oa ta
  have bt := (st b).mpr (.inr rfl)
  obtain ⟨h,old,k⟩ := p b bt C c
  obtain ⟨J,g⟩ := competingSet H Q a θ R C t
  have gh := vNarrow H oa (ordMember ot bt) old.1.1.1 old.1.2.1
  obtain ⟨j,gj,r⟩ := successorVector (J:=J) H (vWide ot (.inl bt) gh)
  exact ⟨j,successorSolved H oa ot ta mo hr st g old gj r,
    .inr ⟨b,J,h,bt,g,(k h).mpr rfl,.inl ⟨st,r⟩⟩⟩

theorem limitCandidate (H : ZF V) (hw : omega w) (oa : ord a) (ta : le t a)
    (mo : rowMono Q a) (hr : rules R θ) (c : capList w θ a C)
    (p : prior w a θ R Q A t) (lt : lim t)
    (he : graph e (el a) (el w)) (ei : ∀ x y i, val e x i → val e y i → x = y)
    (sched : schedule w a θ R Q l) :
    ∃ j, solved Q a θ R C t j ∧ recipe w a θ R Q e l A t C j := by
  have ot := ordLe oa ta
  obtain ⟨b,lb⟩ := lastBaseExists H ot lt.1
  obtain ⟨h,old,k⟩ := p b lb.1 C c
  have gh := vNarrow H oa (ordMember ot lb.1) old.1.1.1 old.1.2.1
  obtain ⟨J,B,sys,bk,sm,stop⟩ := sched C t ot lt.1
  obtain ⟨r,g,ev,hi,_,cof⟩ := cofinalSequence H hw oa he ei ot lt ta lb.1
  have seq : seqAt e t b w r := ⟨g,ev,hi,cof⟩
  obtain ⟨W,m⟩ := makeRows H hw oa ta lb c p seq bk.1 (fun n U v => (sm n U v).1)
  have all (n f : V) (nf : val W n f) : competing Q a θ R C t f := rowsGood ot p seq m nf
  have vec (n f : V) (nf : val W n f) : vector f θ t :=
    vNarrow H oa ot (all n f nf).1.1 (all n f nf).2.1
  obtain ⟨j,gj,q⟩ := limitVector (b:=b) H ot (vWide ot (.inl lb.1) gh) vec
  have reach := blockReach H oa ot ta mo lb sys gj q vec (rowsCofinal p seq m sm)
  have hsol := limitSolved H oa ot ta mo hr lb sys old gj q hw m.1 bk.1 all
    (fun _ _ _ u v => rowsCap p seq m bk.1 u v) stop reach
  exact ⟨j,hsol,.inr ⟨b,J,h,lb.1,sys,(k h).mpr rfl,.inr ⟨lt,lb,B,W,bk,m,q⟩⟩⟩

theorem recipeUnique (H : ZF V) (ot : ord t) (c : capList w θ a C)
    (p : prior w a θ R Q A t) (gj : vector j θ a) (gk : vector k θ a)
    (qj : recipe w a θ R Q e l A t C j) (qk : recipe w a θ R Q e l A t C k) : j = k := by
  rcases qj with ⟨n,u⟩|⟨b,J,h,bt,m,q,z⟩
  · rcases qk with ⟨_,v⟩|⟨b,_,_,bt,_⟩
    · refine graphEq H gj gk ?_
      intro i y
      constructor
      · intro h
        have hi := (typed gj h).1
        exact unique gj (u i hi) h ▸ v i hi
      · intro h
        have hi := (typed gk h).1
        exact unique gk (v i hi) h ▸ u i hi
    · exact (n b bt).elim
  rcases qk with ⟨n,_⟩|⟨d,K,f,_,m',q',z'⟩
  · exact (n b bt).elim
  have jk := poolEq H m m'
  subst K
  rcases z with ⟨s,u⟩|⟨lt,lb,B,W,bk,rs,cm⟩
  · rcases z' with ⟨s',v⟩|⟨lt,_⟩
    · have eq := baseUnique H ot (succLast H ot s) (succLast H ot s')
      subst d
      have ef := priorEq p bt c q q'
      subst f
      exact graphEq H gj gk fun i y => (u i y).trans (v i y).symm
    · exact (lt.2 ⟨b,s⟩).elim
  · rcases z' with ⟨s,_⟩|⟨_,lb',B',W',bk',rs',cm'⟩
    · exact (lt.2 ⟨d,s⟩).elim
    · have eq := baseUnique H ot lb lb'
      subst d
      have ef := priorEq p bt c q q'
      have eb := bankEq H bk bk'
      subst f B'
      have ew := rowTableEq H rs rs'
      subst W'
      exact graphEq H gj gk fun i y => (cm i y).trans (cm' i y).symm
end IU4103
