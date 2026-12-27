import IU611StageEdge

/-! The projection substitution (U,U,ordinals) from a new context
(candidate,U,value,ordinals), with the original tail unchanged. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable [z : ZF M] {a b c d e f g h i j k l m n p q r s t v w x y : M.obj}

def Shift (M : Sets.{u}) (g : M.obj) :=
  ∀ i, M.mem i M.omega → ((i = M.one ∧ M.app g i = M.one) ∨
    (i ≠ M.one ∧ M.app g i = M.succ i))

theorem shiftExists (M : Sets.{u}) [Z : ZF M] : ∃ g, M.Map g M.omega M.omega ∧ Shift M g := by
  let R := fun i j => (i = M.one ∧ j = M.one) ∨ (i ≠ M.one ∧ j = M.succ i)
  apply indexMap (R:=R)
  · apply D.binary;unfold R;fo
  · intro i hi
    by_cases h : i = M.one
    · exact ⟨_,hi,.inl ⟨h,h⟩⟩
    exact ⟨_,Z.infinity.1.2 _ hi,.inr ⟨h,rfl⟩⟩
  intro i _ j k p q
  rcases p with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases q with ⟨l,rfl⟩|⟨l,rfl⟩
  · rfl
  · exact (l h).elim
  · exact (h l).elim
  rfl

variable {u r' s' t' : M.obj}

theorem shiftPull (g₁ : Shift M g) (ms : M.Map s M.omega a)
    (mt : M.Map t M.omega a) (mw : M.Map w M.omega a)
    (mt' : M.Map t' M.omega a) (ms' : M.Map s' M.omega a) (mr' : M.Map r' M.omega a)
    (ht : Pushes M u s t) (hw : Pushes M u t w)
    (ht' : Pushes M v s t') (hs' : Pushes M u t' s') (hr' : Pushes M y s' r') :
    Pull M g w r' := by
  intro i hi
  rcases pred hi with rfl|⟨i,l,rfl⟩
  · have e := ((g₁ _ z.infinity.1.1).resolve_left fun e => nonzero _ e.1.symm).2
    rw [e,hw.zero mw,hr'.next ms' mr' z.infinity.1.1,hs'.zero ms']
  rw [hw.next mt mw l]
  rcases pred l with rfl|⟨i,k,rfl⟩
  · have e := ((g₁ _ hi).resolve_right fun e => e.1 rfl).2
    rw [e,ht.zero mt,Sets.one,hr'.next ms' mr' z.infinity.1.1,hs'.zero ms']
  have no : M.succ (M.succ i) ≠ M.one := fun e => nonzero _ (succEq l z.infinity.1.1 e)
  have e := ((g₁ _ hi).resolve_left fun e => no e.1).2
  rw [e,hr'.next ms' mr' hi,hs'.next mt' ms' l,ht'.next ms mt' k,ht.next ms mt k]

theorem Pushes.member (h : Pushes M x s t) (mt : M.Map t M.omega a) : M.mem x a := by
  rw [←h.zero mt]
  exact (mt.2 _ z.infinity.1.1).1

theorem realizeMember (hb : Stacks M a b) (h : Realizes M b d u v n f x) :
    M.mem x a ∧ M.mem u a ∧ M.mem v a := by
  obtain ⟨_,_,_,_,_,ht,hw,hr,_,p,q,k,_⟩ := h
  exact ⟨k.member ((hb _).mp hr),q.member ((hb _).mp hw),p.member ((hb _).mp ht)⟩

def Projects (M : Sets.{u}) (b d e : M.obj) :=
  ∀ u v n f y, Realizes M b e u v n f y ↔
    ∃ g, Realizes M b d u u n f g ∧ M.atPair g v y

theorem projectTruth (ha : M.isTrans a) (hb : Stacks M a b) (d₁ : Truth M a b d) :
    ∃ e, Truth M a b e ∧ Projects M b d e := by
  obtain ⟨g,mg,shift⟩ := shiftExists M
  obtain ⟨l,ml,hl⟩ := liftExists mg
  obtain ⟨_,td,ed⟩ := d₁.reindex hb ml
  obtain ⟨_,te,ee⟩ := edgeTruth ha hb
  obtain ⟨_,p,q⟩ := td.conj te
  obtain ⟨_,k,h⟩ := p.ex
  refine ⟨_,k,fun u v n f y => ?_⟩
  constructor
  · rintro ⟨s,t',s',r',hs,ht',hs',hr',tail,tt',ss',rr',e⟩
    obtain ⟨x,w',hx,hw',ww',o⟩ := (h _ hr').mp e
    obtain ⟨m,c⟩ := (q _ hw').mp o
    have ms := (hb _).mp hs
    have mt' := (hb _).mp ht'
    have ms' := (hb _).mp hs'
    have mr' := (hb _).mp hr'
    have mw' := (hb _).mp hw'
    have hu := ss'.member ms'
    obtain ⟨t,mt,tt⟩ := prepend ms hu
    obtain ⟨w,mw,ww⟩ := prepend mt hu
    obtain ⟨r,mr,rr⟩ := prepend mw hx
    have pull := shiftPull shift ms mt mw mt' ms' mr' tt ww tt' ss' rr'
    have e₀ := (ed _ _ ((hb _).mpr mr) hw'
      (pull.lift mg hl mw mr' mr mw' rr ww')).mpr m
    refine ⟨x,⟨_,_,_,_,hs,(hb _).mpr mt,(hb _).mpr mw,(hb _).mpr mr,tail,tt,ww,rr,e₀⟩,?_⟩
    have edge := (ee _ hw').mp c
    rw [pushView mw' ww' mr',pushView mr' rr' ms',
      pushView ms' ss' mt',pushView mt' tt' ms] at edge
    exact edge
  rintro ⟨x,⟨s,t,w,r,hs,ht,hw,hr,tail,tt,ww,rr,e⟩,edge⟩
  have ms := (hb _).mp hs
  have mt := (hb _).mp ht
  have mw := (hb _).mp hw
  have mr := (hb _).mp hr
  have hx := rr.member mr
  obtain ⟨hv,hy⟩ := stageComponents ha hx edge
  obtain ⟨t',mt',tt'⟩ := prepend ms hv
  obtain ⟨s',ms',ss'⟩ := prepend mt' (tt.member mt)
  obtain ⟨r',mr',rr'⟩ := prepend ms' hy
  obtain ⟨w',mw',ww'⟩ := prepend mr' hx
  have pull := shiftPull shift ms mt mw mt' ms' mr' tt ww tt' ss' rr'
  have hw' := (hb _).mpr mw'
  have hr' := (hb _).mpr mr'
  refine ⟨_,_,_,_,hs,(hb _).mpr mt',(hb _).mpr ms',hr',tail,tt',ss',rr',
    (h _ hr').mpr ⟨_,_,hx,hw',ww',(q _ hw').mpr ⟨(ed _ _ hr hw'
      (pull.lift mg hl mw mr' mr mw' rr ww')).mp e,(ee _ hw').mpr ?_⟩⟩⟩
  rw [pushView mw' ww' mr',pushView mr' rr' ms',pushView ms' ss' mt',pushView mt' tt' ms]
  exact edge

theorem RelativeOD.lookup (h : RelativeOD M u u g) (e : M.atPair g v x)
    (un : ∀ y, M.atPair g v y → y = x) : RelativeOD M u v x := by
  obtain ⟨i,p,n,f,t,b,d,k,s,h,hn,hf,o⟩ := h
  obtain ⟨_,⟨_,r⟩,l⟩ := projectTruth k.trans s ⟨_,h⟩
  refine ⟨_,_,_,_,_,_,_,k,s,r,hn,hf,fun y => (l u v n f y).trans ?_⟩
  constructor
  · rintro ⟨x',q,hx'⟩
    rw [(o _).mp q] at hx'
    exact un _ hx'
  rintro rfl
  exact ⟨_,(o _).mpr rfl,e⟩

end IU611.L
