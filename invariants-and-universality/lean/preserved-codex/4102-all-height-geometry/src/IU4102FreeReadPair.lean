import IU4102FreeMaskSupply
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def LinkedRank (w a L W E S E' d z t t' X I Y I' f J J' b : V) : Prop :=
  ∀ i F₀ F₁, val f b i → val J i F₀ → val J' i F₁ →
    LetterLink w a L W E S E' d z t t' X I Y I' b i F₀ F₁

def linkedRankF (w a L W E S E' d z t t' X I Y I' f J J' b : Nat) : F :=
  .all <| .all <| .all <| .imp (valF (f+3) (b+3) 2) <| .imp (valF (J+3) 2 1) <|
    .imp (valF (J'+3) 2 0) <| letterLinkF (w+3) (a+3) (L+3) (W+3) (E+3) (S+3) (E'+3) (d+3) (z+3) (t+3) (t'+3) (X+3) (I+3) (Y+3) (I'+3) (b+3) 2 1 0

theorem linkedRankS (s : Nat → V) (w a L W E S E' d z t t' X I Y I' f J J' b : Nat) :
    sat (linkedRankF w a L W E S E' d z t t' X I Y I' f J J' b) s ↔
      LinkedRank (s w) (s a) (s L) (s W) (s E) (s S) (s E') (s d) (s z) (s t) (s t') (s X) (s I) (s Y) (s I') (s f) (s J) (s J') (s b) := by
  simp only [linkedRankF,LinkedRank,sat,valS,letterLinkS,push]

def PriorLinks (w a L W E S E' d z t t' X I Y I' f J J' b : V) : Prop :=
  ∀ c, c ∈ b → LinkedRank w a L W E S E' d z t t' X I Y I' f J J' c ∧ LinkedRank w a L W E S E' d z t' t Y I' X I f J' J c

theorem PriorLinks.swap {w a L W E S E' d z t t' X I Y I' f J J' b : V}
    (prior : PriorLinks w a L W E S E' d z t t' X I Y I' f J J' b) : PriorLinks w a L W E S E' d z t' t Y I' X I f J' J b :=
  fun c cb => ⟨(prior c cb).2,(prior c cb).1⟩

structure ReadPair (w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D' : V) : Prop where
  bank : FixedBank w a L C E W P A G K M X₀ B
  nats : omega w
  height : ord a
  ladders : ladder w a L
  rows : tower w a L C E Q
  free : FreeLadder w a L u v d f S
  inner : tower w d S C' E' Q'
  zero : z ∈ w ∧ void z
  triple : ∀ i n r, rel L i n r → TripleRank w a z r
  reserve : ReservedTag C' E' z g e
  anchor : val B D₀ T
  good : ∀ i F₀, val T i F₀ → DistinctNodes E i F₀
  dom : ∀ p, p ∈ U ↔ RankedCode C' d p
  left : FreeRun w a L W u v d f S C' E' z g e D₀ U J₀ B t D X I J
  right : FreeRun w a L W u v d f S C' E' z g e D₀ U J₀ B t' D' Y I' J'

variable {w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D' : V}

theorem ReadPair.swap (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D') :
    ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t' t Y I' X I J' J D' D :=
  ⟨p.bank,p.nats,p.height,p.ladders,p.rows,p.free,p.inner,p.zero,p.triple,p.reserve,p.anchor,
    p.good,p.dom,p.right,p.left⟩

theorem ReadPair.simulated (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D')
    (top : rel E' d t t') : LayerSimulation E' X Y := by
  obtain ⟨r,rD,rt,rd,rx,_⟩ := p.left.names
  obtain ⟨s,sD,st,sd,sy,_⟩ := p.right.names
  exact (allDescendantsEquivalent H p.nats (leOrd p.height p.free.bounds.2.2) p.free.ladder'
    p.inner p.zero.2 p.dom rd sd rx sy ((p.dom r).mpr ⟨d,t,.inr rfl,p.left.root,rt⟩)
    ⟨d,t,t',rt,st,top⟩).1

theorem ReadPair.before (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D') :
    ∀ i, i ∈ u → ∀ s, val J i s ↔ val T i s :=
  p.left.agrees H p.bank p.nats p.height p.ladders p.rows p.free p.anchor

theorem ReadPair.earlierHits (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D')
    {b i R R' : V} (bi : val f b i) (prior : PriorLinks w a L W E S E' d z t t' X I Y I' f J J' b)
    (pr : past J i R) (pr' : past J' i R') (top : rel E' d t t') :
    ∀ r s s', val R r s → val R' r s' → hit E r s s' := by
  have h := p.bank
  have hw := p.nats
  have ha := p.height
  have lad := p.ladders
  have tw := p.rows
  have free := p.free
  intro r s s' rs rs'
  obtain ⟨ri,js⟩ := (valPast pr).mp rs
  have js' := ((valPast pr').mp rs').2
  have gs := h.typedAt p.left.eval js
  by_cases ru : r ∈ u
  · have e := unique ((h.eval D₀ T).mp p.anchor).2.1 ((p.swap.before H r ru s').mp js')
      ((p.before H r ru s).mp js)
    subst s'
    exact fun k x kx => ⟨k,x,kx,(towerEquiv H tw lad ha (.inl (ha.1 u
      (subOfLe ha free.bounds.2.1 u free.bounds.1) r ru))).1 x (typed gs kx).2⟩
  have rv := (leOrd ha free.bounds.2.1).1 i (typed free.order.dom bi).2.1 r ri
  obtain ⟨c,cr⟩ := free.order.onto r rv ru
  have cb := (free.order.mono c b r i cr bi).mpr ri
  exact ((prior c cb).1 r s s' cr js js').surject hw lad h.spaced h.words gs
    (p.simulated H top) p.right.letters.numbers top

theorem ReadPair.atSuccessor (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D')
    {b c i j V₀ : V} (bi : val f b i) (cb : succ c b) (ji : succ j i) (iv : val D i V₀) :
    FreeMasks w a L W S E' d z t X I b c i j V₀ := by
  rcases p.left.data.read H p.height p.free bi iv with ⟨zb,_⟩|⟨c',j',cb',ji',_,m⟩|⟨lb,_⟩
  · exact (zb c (succMem cb)).elim
  · exact (succUniq H cb' cb) ▸ (succUniq H ji' ji) ▸ m
  · exact (lb.2 ⟨c,cb⟩).elim


end IU4102.Native
