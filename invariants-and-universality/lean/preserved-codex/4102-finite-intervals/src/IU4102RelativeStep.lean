import IU4102RelativePadding
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


theorem alignedMask {w C E i b B Z m D U J T f g r s S T' : V}
    (gf : RankedRoster w C i f) (gg : RankedRoster w C i g)
    (gm : SlotMap w Z C b m) (em : Aligned B E i b m)
    (dj : val B D J) (ut : val B U T) (jf : val J i f) (tg : val T i g)
    (dr : val m D r) (us : val m U s) :
    SelectedMatch E i S T' f g ↔ SelectedMatch E b S T' r s := by
  have gr := (typed gm dr).2
  have gs := (typed gm us).2
  constructor
  · intro p k x ks kx
    obtain ⟨x',kx'⟩ := total gf (typed gr kx).1
    obtain ⟨l,y',lt,ly',e⟩ := p k x' ks kx'
    obtain ⟨y,ly⟩ := total gs (typed gg ly').1
    exact ⟨l,y,lt,ly,(em D U J T f g r s k l x' y' x y dj ut jf tg dr us kx' ly' kx ly).mp e⟩
  · intro p k x ks kx
    obtain ⟨x',kx'⟩ := total gr (typed gf kx).1
    obtain ⟨l,y',lt,ly',e⟩ := p k x' ks kx'
    obtain ⟨y,ly⟩ := total gg (typed gs ly').1
    exact ⟨l,y,lt,ly,(em D U J T f g r s k l x y x' y' dj ut jf tg dr us kx ly kx' ly').mpr e⟩

theorem FixedBank.relativeStep (H : ZF V)
    {w a L W C E Q P A G K M X B Z i j b d : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : i ∈ a) (ji : succ j i) (da : le d a) (bd : succ b d) (zx : sub Z X)
    (prior : ∀ r, le r j → AlignedAt w Z C B E r b) :
    AlignedAt w Z C B E i d := by
  have ba : le b a := .inl (subOfLe ha da b (succMem bd))
  obtain ⟨p,ip⟩ := total h.layout.parents (show i ∈ a ∧ ∃ j, succ j i from ⟨ia,j,ji⟩)
  obtain ⟨m,gm,em⟩ := prior j (.inr rfl)
  obtain ⟨n,gn,en⟩ := h.parentAligned H hw ha lad tw ji ip ba prior
  obtain ⟨g,bg⟩ := total h.first ba
  obtain ⟨s,bs⟩ := total h.second ba
  have tag := h.tags b g s bg bs
  obtain ⟨c,gc,ec⟩ := recodeSlots H hw tw h.raw zx ia ji da bd tag gm gn
  refine ⟨c,gc,?_⟩
  intro D U J T f f' r r' k l x y v v' dj ut jf tf dr ur kx ly kv lv
  obtain ⟨d₁,ev⟩ := (h.eval D J).mp dj
  obtain ⟨d₂,ev'⟩ := (h.eval U T).mp ut
  have rd := (h.raw D).mp d₁
  have ru := (h.raw U).mp d₂
  obtain ⟨R,p₁,S,t,G₁,K₁,a₁,⟨pr,ip₁,is',jt,jg,jh,ja,xx⟩⟩ :=
    actualSuccessorRungRead H ia ji ev jf kx
  obtain ⟨R',p₂,S',t',G₂,K₂,a₂,⟨ps,ip₂,is'',jt',jg',jh',ja',yy⟩⟩ :=
    actualSuccessorRungRead H ia ji ev' tf ly
  obtain ⟨s₁,A₁,o,u,m₁,id',ka,do',du,km,row⟩ := ec D r k v dr kv
  obtain ⟨s₂,A₂,o',u',m₂,iu',la,uo,uu,lm,row'⟩ := ec U r' l v' ur lv
  have e₁ := unique h.layout.parents ip₁ ip
  have e₂ := unique h.layout.parents ip₂ ip
  have e₃ := unique rd.family id' is'
  have e₄ := unique ru.family iu' is''
  have e₅ := unique h.first jg' jg
  have e₆ := unique h.second jh' jh
  have e₇ := unique h.defaults ja' ja
  subst p₁; subst p₂; subst s₁; subst s₂; subst G₂; subst K₂; subst a₂
  have one (r t n m : V) (u : ParentCoord p k r n) (v : ParentCoord p l t m) : r = t :=
    physicalParentRank H lad h.spaced ((h.parents i p k r n ip).mp u)
      ((h.parents i p l t m ip).mp v)
  have rp := evaluationPast ha ia ev pr
  have sp := evaluationPast ha ia ev' ps
  have gd := rd.successor i j S is' ji
  have gu := ru.successor i j S' is'' ji
  have gt := rp.typedRows j t jt
  have gt' := sp.typedRows j t' jt'
  have j₁ := ((valPast pr).mp jt).2
  have j₂ := ((valPast ps).mp jt').2
  have ker := actualSuccessorSlotKernel H hw ha lad tw (.inl ia) ji h.defaults h.codes h.reads
    (h.layout.plan i j p ip ji) rp.family sp.family rp.typedRows sp.typedRows one
    (h.tags j G₁ K₁ jg jh) gd gu gt gt' ka la xx yy
  have solve := taggedRowExact H hw ha lad tw da bd tag (typed gd ka).2 (typed gu la).2
    (typed gm do').2 (typed gm uo).2 row row'
  exact ker.trans (Iff.trans (and_congr (alignedMask gt gt' gm em dj ut j₁ j₂ do' uo)
    (and_congr (alignedMask gt' gt gm em ut dj j₂ j₁ uo do')
      (en D U J T R R' u u' k l m₁ m₂ dj ut pr ps du uu km lm))) solve.symm)

end IU4102.Native
