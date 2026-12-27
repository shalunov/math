import IU4102FreeLocalTest
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D' : V}

theorem ReadPair.successor (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D')
    {b i F₀ F₁ : V} (bi : val f b i) (jf : val J i F₀) (jf' : val J' i F₁)
    (prior : PriorLinks w a L W E S E' d z t t' X I Y I' f J J' b)
    {j : V} (ji : succ j i) : LetterLink w a L W E S E' d z t t' X I Y I' b i F₀ F₁ := by
  have h := p.bank
  have hw := p.nats
  have ha := p.height
  have lad := p.ladders
  have tw := p.rows
  have free := p.free
  have ia := subOfLe ha free.bounds.2.1 i (typed free.order.dom bi).2.1
  have ja : le j a := .inl (ha.1 i ia j (succMem ji))
  have gf := h.typedAt p.left.eval jf
  have gf' := h.typedAt p.right.eval jf'
  obtain ⟨dx,ev⟩ := (h.eval D J).mp p.left.eval
  obtain ⟨dx',ev'⟩ := (h.eval D' J').mp p.right.eval
  have rd := (h.raw D).mp dx
  have rd' := (h.raw D').mp dx'
  obtain ⟨V₀,iv⟩ := total rd.family ia
  obtain ⟨V₁,iv'⟩ := total rd'.family ia
  have gv := rd.successor i j V₀ iv ji
  have gv' := rd'.successor i j V₁ iv' ji
  obtain ⟨pp,ip⟩ := total h.layout.parents (show i ∈ a ∧ ∃ j, succ j i from ⟨ia,j,ji⟩)
  obtain ⟨g₀,jg⟩ := total h.first ja
  obtain ⟨g₁,jg'⟩ := total h.second ja
  obtain ⟨d₀,jd⟩ := total h.defaults ja
  obtain ⟨R,pr⟩ := pastExists H J i
  obtain ⟨R',pr'⟩ := pastExists H J' i
  have rp := evaluationPast ha ia ev pr
  have rp' := evaluationPast ha ia ev' pr'
  have test {k l r s x y : V} (rk : FreeSlot a L W i r k) (sl : FreeSlot a L W i s l)
      (rx : val F₀ r x) (sy : val F₁ s y) :
      (rel E i x y → LetterEq E' X I Y I' b k l ∧
        (Flagged S E' d z t X I b k ↔ Flagged S E' d z t' Y I' b l)) ∧
      (rel E' d t t' → LetterEq E' X I Y I' b k l → ParentKernel E pp R R' r s →
        rel E i x y) := by
    obtain ⟨m,rm⟩ := total gv (typed gf rx).1
    obtain ⟨n,sn⟩ := total gv' (typed gf' sy).1
    obtain ⟨U,V₀',pu,jU,ax⟩ := h.specifiedRung H ia ji ip jg jg' jd p.left.eval iv jf rx
    obtain ⟨U',V₁',pu',jU',ay⟩ := h.specifiedRung H ia ji ip jg jg' jd p.right.eval iv' jf' sy
    have er := pastEqualityFromValues H pu pr (fun _ _ _ => Iff.rfl)
    have er' := pastEqualityFromValues H pu' pr' (fun _ _ _ => Iff.rfl)
    subst U; subst U'
    have comparison := p.localMasks H bi ji ((valPast pr).mp jU).2 ((valPast pr').mp jU').2
      iv iv' rk sl rm sn prior
    have ker := actualSuccessorSlotKernel H hw ha lad tw (.inl ia) ji h.defaults h.codes h.reads
      (h.layout.plan i j pp ip ji) rp.family rp'.family rp.typedRows rp'.typedRows
      (fun u v k l ru sv => physicalParentRank H lad h.spaced
        ((h.parents i pp r u k ip).mp ru) ((h.parents i pp s v l ip).mp sv))
      (h.tags j g₀ g₁ jg jg') gv gv' (rp.typedRows j V₀' jU) (rp'.typedRows j V₁' jU') rm sn ax ay
    refine ⟨fun eq => comparison.1 ⟨(ker.mp eq).1,(ker.mp eq).2.1⟩,?_⟩
    intro top eq par
    have m' := comparison.2 top eq
    exact ker.mpr ⟨m'.1,m'.2,par⟩
  refine ⟨fun _ _ _ _ _ _ rk sl rx sy => (test rk sl rx sy).1,?_⟩
  intro top k l r x lw rk rx eq
  obtain ⟨s,sw,sl,par⟩ := fixedSlotUnderParent H hw ha lad tw h.toFixedHardware ia ji rp rp'
    (p.earlierHits H bi prior pr pr' top) (typed gf rx).1 lw
  obtain ⟨y,sy⟩ := total gf' sw
  exact ⟨s,y,sl,sy,(test rk sl rx sy).2 top eq (par pp ip)⟩

end IU4102.Native
