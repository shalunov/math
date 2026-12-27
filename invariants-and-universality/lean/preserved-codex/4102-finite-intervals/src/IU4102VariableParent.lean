import IU4102DirectedPlacement
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


/-- Matching a physical child across two different pasts uses just
one direction of inclusion at the parent rank. -/
theorem maskAtMatchingParent (H : ZF V)
    {w a L C E Q W P A G K M i j R S U D k d v : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (b : FixedHardware w a L C E W P A G K M) (ia : i ∈ a) (sj : succ j i)
    (pr : ReadPast w C i R) (ps : ReadPast w C i S)
    (matches' : ∀ r f g, val R r f → val S r g → hit E r f g)
    (ph : PhysicalMaskAt w a L W i U D)
    (kw : k ∈ w) (dw : d ∈ w) (dv : val U d v) :
    ∃ l, l ∈ w ∧ val D l v ∧ ∀ p, val P i p → ParentKernel E p R S k l := by
  by_cases par : ∃ r m, PhysicalParent w a L W i k r m
  · obtain ⟨r,m,km⟩ := par
    have p := physicalParentTyped H hw lad b.words sj km
    have ri := (sj r).mpr p.2.1
    obtain ⟨f,rf⟩ := total pr.family ri
    obtain ⟨g,rg⟩ := total ps.family ri
    obtain ⟨x,mx⟩ := total (pr.typedRows r f rf) p.2.2
    obtain ⟨m',y,my,xy⟩ := matches' r f g rf rg m x mx
    have mw := (typed (ps.typedRows r g rg) my).1
    have ⟨n,q,t,u,e,c,⟨s,sa,nw,qw,sq,ni,nr⟩,_,_,_,_,_⟩ := km
    rcases ph with ⟨s',n',b',⟨sa',ni'⟩,ib,mask⟩|⟨no,_⟩
    · have en := (b.spaced.noOverlap s' s n' n i sa' sa ni' ni).2
      subst n'
      obtain ⟨l,lw,lm,lv⟩ := physicalChildMaskFromParent H hw b.words sa nw qw sq ni nr mw ib mask dw dv
      exact ⟨l,lw,lv,fun p ip => .inr ⟨r,x,y,⟨m,f,(b.parents i p k r m ip).mpr km,rf,mx⟩,
        ⟨m',g,(b.parents i p l r m' ip).mpr lm,rg,my⟩,xy⟩⟩
    · exact (no ⟨s,n,sa,ni⟩).elim
  · obtain ⟨l,lw,lv,pp⟩ := maskAtSameParent H hw ha lad tw b ia sj pr ph kw dw dv
    refine ⟨l,lw,lv,?_⟩
    intro p ip
    rcases pp p ip with e|⟨r,_,_,⟨m,_,h',_⟩,_⟩
    · exact .inl e
    · exact (par ⟨r,m,(b.parents i p k r m ip).mp h'⟩).elim

structure LiveSuccessor (w C E A G K M P D i j R f prev slots masks payload : V) : Prop where
  step : RawSuccessorAt w C A G K M P D i j R f
  prior : val R j prev
  raw : val D i payload
  logical : RankedRoster w C i slots
  mask : LogicalMaskBank w E j slots prev masks
  cover : ∀ k x, val slots k x → RosterCovers E j x prev

theorem LiveSuccessor.ranked
    {w C E A G K M P D i j R f prev slots masks payload : V}
    (v : LiveSuccessor w C E A G K M P D i j R f prev slots masks payload) :
    RankedRoster w C i f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := v.step
  exact h.1

theorem liveChildComparison (H : ZF V)
    {w a L W C E Q A G K M P D D' i j R S f f' t t' b b' m m' raw raw'
      k l d e x y p q U V' : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (h : FixedHardware w a L C E W P A G K M) (ia : i ∈ a) (sj : succ j i)
    (pr : ReadPast w C i R) (ps : ReadPast w C i S)
    (rd : RawAddressData w a D) (rd' : RawAddressData w a D')
    (v : LiveSuccessor w C E A G K M P D i j R f t b m raw)
    (v' : LiveSuccessor w C E A G K M P D' i j S f' t' b' m' raw')
    (dx : val b d x) (ey : val b' e y) (du : val m d U) (ev : val m' e V')
    (ku : val raw k U) (lv : val raw' l V') (kp : val f k p) (lq : val f' l q) :
    ∃ Z, val P i Z ∧ (rel E i p q ↔ rel E i x y ∧ ParentKernel E Z R S k l) := by
  obtain ⟨Z,c,r,g,h',u,iz,ic,jr,jg,jh,ju,hf⟩ := v.step
  obtain ⟨Z',c',r',g',h'',u',iz',ic',jr',jg',jh',ju',hf'⟩ := v'.step
  have e₁ := unique h.layout.parents iz' iz
  have e₂ := unique rd.family ic v.raw
  have e₃ := unique rd'.family ic' v'.raw
  have e₄ := unique pr.family jr v.prior
  have e₅ := unique ps.family jr' v'.prior
  have e₆ := unique h.first jg' jg
  have e₇ := unique h.second jh' jh
  have e₈ := unique h.defaults ju' ju
  subst Z'; subst c; subst c'; subst r; subst r'; subst g'; subst h''; subst u'
  have one (r s n t : V) (p : ParentCoord Z k r n) (q : ParentCoord Z l s t) : r = s :=
    physicalParentRank H lad h.spaced ((h.parents i Z k r n iz).mp p)
      ((h.parents i Z l s t iz).mp q)
  exact ⟨Z,iz,actualSymbolChildKernel H hw ha lad tw (.inl ia) sj h.defaults h.codes h.reads
    (h.layout.plan i j Z iz sj) pr.family ps.family pr.typedRows ps.typedRows one
    (h.tags j g h' jg jh) (rd.successor i j raw v.raw sj) (rd'.successor i j raw' v'.raw sj)
    (pr.typedRows j t v.prior) (ps.typedRows j t' v'.prior)
    ((successorDiagramRow H tw (.inl ia) sj x).mp (typed v.logical dx).2)
    ((successorDiagramRow H tw (.inl ia) sj y).mp (typed v'.logical ey).2) ku lv
    (actualLogicalMaskRead v.logical v.mask dx du) (actualLogicalMaskRead v'.logical v'.mask ey ev)
    (v.cover d x dx) (v'.cover e y ey) ((hf.2 k p).mp kp).2 ((hf'.2 l q).mp lq).2⟩

end IU4102.Native
