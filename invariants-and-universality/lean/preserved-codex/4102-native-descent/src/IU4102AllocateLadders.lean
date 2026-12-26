import IU4102TripleRanks
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def AtLimitIndex (a I n t : V) : Prop := le t a ∧ lim t ∧ val I t n

def atLimitIndexF (a I n t : Nat) : F :=
  both (alt (.mem t a) (.eq t a)) (both (limF t) (valF I t n))

theorem atLimitIndexS (s : Nat → V) (a I n t : Nat) :
    sat (atLimitIndexF a I n t) s ↔ AtLimitIndex (s a) (s I) (s n) (s t) := by
  simp only [atLimitIndexF,AtLimitIndex,andS,orS,sat,limS,valS,le]

def FreshAllocation (w I S t n R f : V) : Prop :=
  ∃ b q, firstOn t (BoundedTrace t R n) b ∧ CofinalReference w t I b q ∧ FreshRun w t S b q f

def freshAllocationF (w I S t n R f : Nat) : F :=
  ex <| ex <| both (.mem 1 (t+2)) <| both (boundedTraceF (t+2) (R+2) (n+2) 1) <|
    both (.all (.imp (.mem 0 2) (.imp (boundedTraceF (t+3) (R+3) (n+3) 0) .bot))) <|
    both (cofinalReferenceF (w+2) (t+2) (I+2) 1 0) (freshRunF (w+2) (t+2) (S+2) 1 0 (f+2))

theorem freshAllocationS (s : Nat → V) (w I S t n R f : Nat) :
    sat (freshAllocationF w I S t n R f) s ↔
      FreshAllocation (s w) (s I) (s S) (s t) (s n) (s R) (s f) := by
  simp only [freshAllocationF,FreshAllocation,firstOn,exS,andS,sat,boundedTraceS,
    cofinalReferenceS,freshRunS,push,Not]
  exact exists_congr fun _ => exists_congr fun _ => ⟨
    fun ⟨x,y,z,h,v⟩ => ⟨⟨x,y,z⟩,h,v⟩,fun ⟨⟨x,y,z⟩,h,v⟩ => ⟨x,y,z,h,v⟩⟩

def AllocateStep (w a I S z n R y : V) : Prop :=
  (n ∈ w ∧ ∃ t f, AtLimitIndex a I n t ∧ FreshAllocation w I S t n R f ∧ pair y t f) ∨
    ((n ∉ w ∨ ¬ ∃ t, AtLimitIndex a I n t) ∧ y = z)

def allocateStepF (w a I S z n R y : Nat) : F :=
  alt (both (.mem n w) <| ex <| ex <| both (atLimitIndexF (a+2) (I+2) (n+2) 1) <|
    both (freshAllocationF (w+2) (I+2) (S+2) 1 (n+2) (R+2) 0) (pairF (y+2) 1 0))
    (both (alt (.imp (.mem n w) .bot) (.imp (ex (atLimitIndexF (a+1) (I+1) (n+1) 0)) .bot))
      (.eq y z))

theorem allocateStepS (s : Nat → V) (w a I S z n R y : Nat) :
    sat (allocateStepF w a I S z n R y) s ↔ AllocateStep (s w) (s a) (s I)
      (s S) (s z) (s n) (s R) (s y) := by
  simp only [allocateStepF,AllocateStep,orS,andS,sat,exS,atLimitIndexS,freshAllocationS,pairS,push,Not]

def allocateProgram : F := allocateStepF 3 4 5 6 7 1 2 0
def allocateEnvironment (w a I S z : V) : Nat → V :=
  push w (push a (push I (push S fun _ => z)))

theorem allocateProgramS (w a I S z n R y : V) :
    FuncStep allocateProgram (allocateEnvironment w a I S z) n R y ↔ AllocateStep w a I S z n R y := by
  simp only [allocateProgram,allocateEnvironment,FuncStep,allocateStepS,push]

theorem freshAllocationExists (H : ZF V) {w a B I S t n R : V}
    (hw : omega w) (ha : ord a) (aB : succ a B) (hI : maps I B w) (ii : inj I)
    (ta : le t a) (lt : lim t)
    (unbounded : ∀ x, x ∈ t → ∃ y, y ∈ t ∧ y ∈ S ∧ x ∈ y)
    (nw : n ∈ w) (hR : fam R (el n))
    (old : ∀ k s f, k ∈ n → StoredLadder R k s f → ord s ∧ s ≠ t ∧ IncreasingLadder w s f) :
    ∃ f, ∀ g, FreshAllocation w I S t n R g ↔ g = f := by
  have ot := leOrd ha ta
  have tB : le t B := .inl ((aB t).mpr ta)
  obtain ⟨b,fb⟩ := firstExists H ot (BoundedTrace t R n)
    (boundedTraceF 1 2 3 0) (push t (push R fun _ => n))
    (by intro; simp only [boundedTraceS,push]) (by
      obtain ⟨b,f⟩ := finiteLadderTracesBounded H hw ot lt.1 nw hR old
      exact ⟨b,f.1,f⟩)
  obtain ⟨q,eq,_⟩ := cofinalReferenceExists H hw (succOrd ha aB) hI ii tB lt fb.1
  obtain ⟨f,ef⟩ := freshRunExists H hw ot fb.1 unbounded ((eq q).mpr rfl).1
  refine ⟨f,fun g => ⟨?_,fun e => ⟨b,q,fb,(eq q).mpr rfl,(ef g).mpr e⟩⟩⟩
  rintro ⟨c,r,fc,qr,rf⟩
  have e := firstUnique H ot fc fb
  subst c
  have e := (eq r).mp qr
  subst r
  exact (ef g).mp rf

theorem freshAllocationCorrect (H : ZF V) {w a B I S t n R f : V}
    (hw : omega w) (ha : ord a) (aB : succ a B) (hI : maps I B w) (ii : inj I)
    (ta : le t a) (lt : lim t) (al : FreshAllocation w I S t n R f) :
    IncreasingLadder w t f ∧ ∃ b, BoundedTrace t R n b ∧
      ∀ n y, val f n y → y ∈ S ∧ b ∈ y := by
  obtain ⟨b,q,hb,hq,hf⟩ := al
  obtain ⟨r,er,cr⟩ := cofinalReferenceExists H hw (succOrd ha aB)
    hI ii (.inl ((aB t).mpr ta)) lt hb.1
  have e := (er q).mp hq
  subst r
  obtain ⟨f',s⟩ := freshRunCorrect (leOrd ha ta) hq.1 cr hf
  exact ⟨f',b,hb.2.1,s⟩

theorem notPairEmpty {z x y : V} (zz : void z) (h : pair z x y) : False := by
  obtain ⟨j,_,_,_,e⟩ := h
  exact zz j ((e j).mpr (.inl rfl))

theorem allocationEntry (H : ZF V) {w a B I S z k R y t f : V}
    (hw : omega w) (ha : ord a) (aB : succ a B) (hI : maps I B w) (ii : inj I)
    (zz : void z) (step : AllocateStep w a I S z k R y) (p : pair y t f) :
    AtLimitIndex a I k t ∧ FreshAllocation w I S t k R f ∧ IncreasingLadder w t f := by
  rcases step with ⟨_,t',f',in',fresh,h⟩|⟨_,e⟩
  · obtain ⟨rfl,rfl⟩ := pairInj h p
    exact ⟨in',fresh,(freshAllocationCorrect H hw ha aB hI ii in'.1 in'.2.1 fresh).1⟩
  · exact (notPairEmpty zz (e ▸ p)).elim

theorem allocateTotal (H : ZF V) {w a B I S z : V}
    (hw : omega w) (ha : ord a) (aB : succ a B) (hI : maps I B w) (ii : inj I)
    (zz : void z) (unbounded : ∀ t, le t a → lim t → ∀ x, x ∈ t → ∃ y, y ∈ t ∧ y ∈ S ∧ x ∈ y) :
    RecTotal allocateProgram (allocateEnvironment w a I S z) w := by
  intro n R nw hR
  have en : ∃ y, ∀ s, AllocateStep w a I S z n R s ↔ s = y := by
    by_cases inw : n ∈ w
    · by_cases act : ∃ t, AtLimitIndex a I n t
      · obtain ⟨t,nt⟩ := act
        have old (k u f : V) (kn : k ∈ n) (by' : StoredLadder R k u f) :
            ord u ∧ u ≠ t ∧ IncreasingLadder w u f := by
          obtain ⟨v,kv,vp⟩ := by'
          obtain ⟨P,_,run⟩ := hR.2 k v kn kv
          obtain ⟨uk,_,uf⟩ := allocationEntry H hw ha aB hI ii zz
            ((allocateProgramS w a I S z k P v).mp run) vp
          exact ⟨leOrd ha uk.1,fun e => noSelfMem H n ((unique hI (e ▸ uk.2.2) nt.2.2) ▸ kn),uf⟩
        obtain ⟨f,ef⟩ := freshAllocationExists H hw ha aB hI ii nt.1 nt.2.1
          (unbounded t nt.1 nt.2.1) inw hR.1 old
        obtain ⟨y,p⟩ := pairExists H t f
        refine ⟨y,fun s => ⟨?_,fun e => .inl ⟨inw,t,f,nt,(ef f).mpr rfl,e.symm ▸ p⟩⟩⟩
        rintro (⟨_,u,g,nu,gr,pg⟩|⟨no,_⟩)
        · have e := ii u t n nu.2.2 nt.2.2
          subst u
          have e := (ef g).mp gr
          subst g
          exact pairEq H pg p
        · exact (no.elim (fun e => e inw) (fun e => e ⟨t,nt⟩)).elim
      · exact ⟨z,fun s => ⟨fun h => h.elim (fun ⟨_,t,_,nt,_,_⟩ => (act ⟨t,nt⟩).elim)
          And.right,fun e => .inr ⟨.inr act,e⟩⟩⟩
    · exact ⟨z,fun s => ⟨fun h => h.elim (fun e => (inw e.1).elim)
        And.right,fun e => .inr ⟨.inl inw,e⟩⟩⟩
  obtain ⟨y,ey⟩ := en
  exact ⟨y,fun s => (allocateProgramS w a I S z n R s).trans (ey s)⟩

end IU4102.Native
