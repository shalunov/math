import IU4102RealMasks
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem logicalOrigin {w a L W i U D k v : V}
    (ph : PhysicalMaskAt w a L W i U D) (kv : val D k v) : ∃ d, val U d v := by
  rcases ph with ⟨_,_,_,_,_,m⟩|⟨_,rfl⟩
  · obtain ⟨_,_,d,_,_,dv⟩ := (m.2 k v).mp kv
    exact ⟨d,dv⟩
  · exact ⟨k,kv⟩

theorem maskAppears (H : ZF V) {w a L W i U D d v : V}
    (hw : omega w) (lad : ladder w a L) (sp : SpacedLadders w a L)
    (wrd : PhysicalWordBijections w a L W) (ph : PhysicalMaskAt w a L W i U D)
    (dw : d ∈ w) (dv : val U d v) : ∃ k, k ∈ w ∧ val D k v := by
  rcases ph with ⟨l,n,b,⟨la,ni⟩,ib,m⟩|⟨_,rfl⟩
  · have ll : lim l := by
      obtain ⟨_,lv,_⟩ := ni
      exact (typed lad.1 lv).1.2
    have nw := (sp.omegaSlots l la ll n).mp ⟨i,ni⟩
    obtain ⟨e,_,se⟩ := hw.1.2 n nw
    obtain ⟨b',ib',gb,_,_⟩ := wrd.slots l n i e la ni se
    have eq := wrd.distinct i b' b ib' ib
    subst b'
    obtain ⟨u,gu,_⟩ := constantGraph (A := el n) (B := el w) H ⟨n,fun _ => Iff.rfl⟩ dw
    obtain ⟨_,k,_,_,kv⟩ := childMaskEveryPhysicalParent H se gb m gu dw dv
    exact ⟨k,(typed m.1 kv).1,kv⟩
  · exact ⟨d,dw,dv⟩

/-- The right member of a matching pair is constructed under the same
actual physical parent. The proof also handles root and plain levels. -/
theorem maskAtSameParent (H : ZF V)
    {w a L C E Q W P A G K M i j R U D k d v : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (b : FixedHardware w a L C E W P A G K M) (ia : i ∈ a) (sj : succ j i)
    (pr : ReadPast w C i R) (ph : PhysicalMaskAt w a L W i U D)
    (kw : k ∈ w) (dw : d ∈ w) (dv : val U d v) :
    ∃ l, l ∈ w ∧ val D l v ∧ ∀ p, val P i p → ParentKernel E p R R k l := by
  by_cases par : ∃ r m, PhysicalParent w a L W i k r m
  · obtain ⟨r,m,km⟩ := par
    have mw := (physicalParentTyped H hw lad b.words sj km).2.2
    have ⟨n,q,t,u,e,g,⟨s,sa,nw,qw,sq,ni,nr⟩,_,_,_,_,_⟩ := km
    rcases ph with ⟨s',n',b',⟨sa',ni'⟩,ib,mask⟩|⟨no,_⟩
    · have en := (b.spaced.noOverlap s' s n' n i sa' sa ni' ni).2
      subst n'
      obtain ⟨l,lw,lm,lv⟩ := physicalChildMaskFromParent H hw b.words sa nw qw sq ni nr mw ib mask dw dv
      have ri := (sj r).mpr (physicalParentTyped H hw lad b.words sj km).2.1
      obtain ⟨t,rt⟩ := total pr.family ri
      have gt := pr.typedRows r t rt
      obtain ⟨x,mx⟩ := total gt mw
      exact ⟨l,lw,lv,fun p ip => .inr ⟨r,x,x,⟨m,t,(b.parents i p k r m ip).mpr km,rt,mx⟩,
        ⟨m,t,(b.parents i p l r m ip).mpr lm,rt,mx⟩,
        (towerEquiv H tw lad ha (.inl (ha.1 i ia r ri))).1 x (typed gt mx).2⟩⟩
    · exact (no ⟨s,n,sa,ni⟩).elim
  · obtain ⟨l,lw,lv⟩ := maskAppears H hw lad b.spaced b.words ph dw dv
    refine ⟨l,lw,lv,?_⟩
    intro p ip
    refine .inl ⟨?_,?_⟩
    · rintro ⟨r,m,km⟩
      exact par ⟨r,m,(b.parents i p k r m ip).mp km⟩
    · rintro ⟨r,m,lm⟩
      obtain ⟨n,q,_,_,_,_,⟨s,sa,nw,qw,sq,ni,nr⟩,_⟩ := (b.parents i p l r m ip).mp lm
      obtain ⟨m',km'⟩ := physicalParentAtChild H hw b.words sa nw qw sq ni nr kw
      exact par ⟨r,m',km'⟩

theorem matchSelf {w C E i t U : V}
    (gt : RankedRoster w C i t) (refl : ∀ x, row C i x → rel E i x x) :
    SelectedMatch E i U U t t :=
  fun k x ku kx => ⟨k,x,ku,kx,refl x (typed gt kx).2⟩

theorem maskEquality (H : ZF V) {w C E i t U V' : V}
    (gt : RankedRoster w C i t) (distinct : DistinctNodes E i t)
    (su : sub U w) (sv : sub V' w)
    (uv : SelectedMatch E i U V' t t) (vu : SelectedMatch E i V' U t t) : U = V' := by
  have sub' {S T : V} (sw : sub S w) (m : SelectedMatch E i S T t t) : sub S T := by
    intro k ks
    obtain ⟨x,kx⟩ := total gt (sw k ks)
    obtain ⟨l,y,lt,ly,xy⟩ := m k x ks kx
    exact (distinct k l x y kx ly xy).symm ▸ lt
  exact ext H fun k => ⟨sub' su uv k,sub' sv vu k⟩

theorem fixedSuccessorHit (H : ZF V)
    {w a L C E Q W P A G K M i j R D D' S T U V' f g : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (b : FixedHardware w a L C E W P A G K M) (ia : i ∈ a) (sj : succ j i)
    (pr : ReadPast w C i R) (distinct : ∀ j t, val R j t → DistinctNodes E j t)
    (rd : RawAddressData w a D) (rd' : RawAddressData w a D')
    (left : RawSuccessorAt w C A G K M P D i j R f)
    (right : RawSuccessorAt w C A G K M P D' i j R g)
    (ds : val D i S) (dt : val D' i T)
    (gu : graph U (el w) (fun v => sub v w)) (gv : graph V' (el w) (fun v => sub v w))
    (us : PhysicalMaskAt w a L W i U S) (vt : PhysicalMaskAt w a L W i V' T) :
    hit E i f g ↔ RosterSubset U V' := by
  have rf : RankedRoster w C i f := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := left; exact h.1
  have rg : RankedRoster w C i g := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := right; exact h.1
  have gs := rd.successor i j S ds sj
  have gt := rd'.successor i j T dt sj
  constructor
  · intro h d u du
    obtain ⟨k,kw,ku⟩ := maskAppears H hw lad b.spaced b.words us (typed gu du).1 du
    obtain ⟨x,kx⟩ := total rf kw
    obtain ⟨l,y,ly,xy⟩ := h k x kx
    obtain ⟨v,lv⟩ := total gt (typed rg ly).1
    obtain ⟨t,_,jt,_,eq⟩ := fixedSuccessorKernel H hw ha lad tw b ia sj pr rd rd'
      left right ds dt ku lv kx ly
    obtain ⟨uv,vu,_⟩ := eq.mp xy
    have e := maskEquality H (pr.typedRows j t jt) (distinct j t jt)
      (typed gs ku).2 (typed gt lv).2 uv vu
    exact logicalOrigin vt (e.symm ▸ lv)
  · intro h k x kx
    obtain ⟨u,ku⟩ := total gs (typed rf kx).1
    obtain ⟨d,du⟩ := logicalOrigin us ku
    obtain ⟨d',du'⟩ := h d u du
    obtain ⟨l,lw,lu,par⟩ := maskAtSameParent H hw ha lad tw b ia sj pr vt
      (typed rf kx).1 (typed gv du').1 du'
    obtain ⟨y,ly⟩ := total rg lw
    obtain ⟨t,p,jt,ip,eq⟩ := fixedSuccessorKernel H hw ha lad tw b ia sj pr rd rd'
      left right ds dt ku lu kx ly
    have m := matchSelf (U := u) (pr.typedRows j t jt)
      (towerEquiv H tw lad ha (.inl (ha.1 i ia j (succMem sj)))).1
    exact ⟨l,y,ly,eq.mpr ⟨m,m,par p ip⟩⟩

end IU4102.Native
