import IU4102FreeOldRung
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D' : V}

theorem ReadPair.limit (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D')
    {b i F₀ F₁ : V} (bi : val f b i) (jf : val J i F₀) (jf' : val J' i F₁)
    (prior : PriorLinks w a L W E S E' d z t t' X I Y I' f J J' b)
    (lb : lim b) : LetterLink w a L W E S E' d z t t' X I Y I' b i F₀ F₁ := by
  have h := p.bank
  have hw := p.nats
  have ha := p.height
  have lad := p.ladders
  have tw := p.rows
  have free := p.free
  have hd := leOrd ha free.bounds.2.2
  have ia := subOfLe ha free.bounds.2.1 i (typed free.order.dom bi).2.1
  have ov := leOrd ha free.bounds.2.1
  have li := free.order.limit H ov hd free.bounds.1 bi lb
  have bd : le b d := .inl (typed free.order.dom bi).1
  obtain ⟨K₀,rt,link⟩ := free.link b i bi lb
  obtain ⟨dx,ev⟩ := (h.eval D J).mp p.left.eval
  obtain ⟨dx',ev'⟩ := (h.eval D' J').mp p.right.eval
  apply p.plain H bi jf jf' li.2 lb.2
  intro k l x y kx ly
  obtain ⟨R,q,pr,path,oq⟩ := p.limitPath H bi lb li rt jf kx
  obtain ⟨R',q',pr',path',oq'⟩ := p.swap.limitPath H bi lb li rt jf' ly
  have ker := actualRawPathMaskKernel H hw ha lad tw h.spaced h.layout h.parents ia li
    (fun n r nr => tripleRankIsSucc H hw p.zero.2 (p.triple i n r nr))
    h.defaults h.codes h.tags h.first h.second h.reads ev ev' ((h.raw D).mp dx)
    ((h.raw D').mp dx') pr pr' oq oq' (typed (h.typedAt p.left.eval jf) kx).2
    (typed (h.typedAt p.right.eval jf') ly).2
  have prod := path.readProduct H path' p.left.letters p.right.letters hw free.ladder'
    p.inner bd lb rt.graphAt (rt.distinct H hw) p.zero.2 (free.slots b bd lb)
  constructor
  · intro eq
    apply prod.mpr
    intro n m c j s nm nc mj ms
    obtain ⟨_,m',r,nm',mr,cr⟩ := (link n c).mp nc
    have em := unique rt.graphAt nm' nm
    subst m'
    have test := p.rungTest H bi li path.1 path'.1 mr mj ms cr prior
    exact (test.1 (ker.mp eq m (typed rt.graphAt nm).2)).1
  · intro top eq
    apply ker.mpr
    intro m mw
    obtain ⟨r,mr⟩ := (h.layout.omegaSlots i ia li m).mpr mw
    by_cases ru : r ∈ u
    · exact p.oldRung H ia li mr ru rt path path'
    have rv := ov.1 i (typed free.order.dom bi).2.1 r (ladderRankBelow lad mr)
    obtain ⟨c,cr⟩ := free.order.onto r rv ru
    obtain ⟨j,mj⟩ := total path.1 mw
    obtain ⟨s,ms⟩ := total path'.1 mw
    apply (p.rungTest H bi li path.1 path'.1 mr mj ms cr prior).2 top
    by_cases on' : ∃ n, val K₀ n m
    · obtain ⟨n,nm⟩ := on'
      have nc := (link n c).mpr ⟨(typed rt.graphAt nm).1,m,r,nm,mr,cr⟩
      exact prod.mp eq n m c j s nm nc mj ms
    · have ej := path.blank mj (.inr on')
      have es := path'.blank ms (.inr on')
      subst j; subst s
      exact .inl ⟨blankZero p.zero.2,blankZero p.zero.2⟩


end IU4102.Native
