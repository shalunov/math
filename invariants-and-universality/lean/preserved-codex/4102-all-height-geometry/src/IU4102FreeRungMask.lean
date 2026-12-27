import IU4102FreeLimitEntry
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D' : V}

theorem ReadPair.location (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D')
    {i q m r j : V} (ia : i ∈ a) (li : lim i) (gp : maps q w w)
    (mr : rel L i m r) (mj : val q m j) :
    ∃ k, k ∈ w ∧ PhysicalLocation w L W i q m r k ∧ FreeSlot a L W r k j := by
  have hw := p.nats
  obtain ⟨ell,ew,se⟩ := hw.1.2 m (typed gp mj).1
  obtain ⟨t,pt⟩ := pastExists H q ell
  obtain ⟨wrd,rw,gw⟩ := (p.bank.layout.words i ia li).wordSlots m r ell mr se
  obtain ⟨k,tk⟩ := total gw (pastMaps gp ((omegaOrd H hw).1 ell ew) pt)
  exact ⟨k,(typed gw tk).2,⟨t,wrd,mr,⟨ell,ew,se,pt⟩,rw,tk⟩,
    .inr ⟨i,m,wrd,t,⟨ia,mr⟩,rw,tk,(valPast pt).mpr ⟨succMem se,mj⟩⟩⟩

theorem ReadPair.rungTest (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D')
    {b i m r q q' j l : V} (bi : val f b i) (li : lim i)
    (gp : maps q w w) (gp' : maps q' w w) (mr : rel L i m r) (mj : val q m j) (ml : val q' m l)
    {c : V} (cr : val f c r) (prior : PriorLinks w a L W E S E' d z t t' X I Y I' f J J' b) :
    LocalTest S E' d z t t' X I Y I' c j l (RawMaskAgreeAt w L W E D D' J J' i q q' m) := by
  have h := p.bank
  have hw := p.nats
  have ha := p.height
  have lad := p.ladders
  have free := p.free
  have hd := leOrd ha free.bounds.2.2
  have ia := subOfLe ha free.bounds.2.1 i (typed free.order.dom bi).2.1
  have ri := ladderRankBelow lad mr
  have ra := ha.1 i ia r ri
  have cb := (free.order.mono c b r i cr bi).mpr ri
  have oc := ordMember hd (typed free.order.dom bi).1
  have prev : PriorLinks w a L W E S E' d z t t' X I Y I' f J J' c := fun e ec => prior e (oc.1 c cb e ec)
  obtain ⟨y,yr⟩ := tripleRankIsSucc H hw p.zero.2 (p.triple i m r mr)
  have ya := ha.1 r ra y (succMem yr)
  obtain ⟨k,kw,pk,kj⟩ := p.location H ia li gp mr mj
  obtain ⟨s,sw,ps,sl⟩ := p.location H ia li gp' mr ml
  obtain ⟨dx,ev⟩ := (h.eval D J).mp p.left.eval
  obtain ⟨dx',ev'⟩ := (h.eval D' J').mp p.right.eval
  have rd := (h.raw D).mp dx
  have rd' := (h.raw D').mp dx'
  obtain ⟨V₀,iv⟩ := total rd.family ra
  obtain ⟨V₁,iv'⟩ := total rd'.family ra
  obtain ⟨F₀,jf⟩ := total ev.1 ya
  obtain ⟨F₁,jf'⟩ := total ev'.1 ya
  obtain ⟨M₀,km⟩ := total (rd.successor r y V₀ iv yr) kw
  obtain ⟨M₁,sm⟩ := total (rd'.successor r y V₁ iv' yr) sw
  have ker := rawMaskAgreeAtExact H hw lad (h.layout.words i ia li) rd rd' ev.1 ev'.1
    yr pk ps iv iv' jf jf' km sm (E := E)
  have test := p.localMasks H cr yr jf jf' iv iv' kj sl km sm prev
  exact ⟨fun ok => test.1 (ker.mp ok),fun top eq => ker.mpr (test.2 top eq)⟩


end IU4102.Native
