import IU4102FreeReadPair
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D' : V}

theorem ReadPair.firstData (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D') {i V₀ : V}
    (zi : val f z i) (iv : val D i V₀) :
    ∃ F₀, RealRoster w F₀ ∧ FreeReals w X I z g e F₀ ∧ FirstEntry w a L W i F₀ V₀ := by
  have zz := p.zero.2
  obtain ⟨F₀,g₀,e₀⟩ := p.left.letters.makeReals H p.inner (.inl (typed p.free.order.dom zi).1) zz p.reserve
  rcases p.left.data.read H p.height p.free zi iv with ⟨_,F₁,fr,entry⟩|⟨c,_,cz,_⟩|⟨lz,_⟩
  · exact ⟨F₀,g₀,(e₀ F₀).mpr rfl,((e₀ F₁).mp fr) ▸ entry⟩
  · exact (zz c (succMem cz)).elim
  · exact (lz.1 zz).elim

theorem ReadPair.firstBits (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D')
    {i j r k V₀ M₀ : V} (zi : val f z i) (ji : succ j i) (iv : val D i V₀)
    (rk : FreeSlot a L W i r k) (rm : val V₀ r M₀) :
    ∃ v, FreeReal X I z g e k v ∧ graph v (el w) Bits ∧ SupportBits w v M₀ := by
  obtain ⟨F₀,g₀,e₀,ent⟩ := p.firstData H zi iv
  have no : ¬ (void i ∨ lim i) := fun h => h.elim (fun e => e j (succMem ji))
    (fun e => e.2 ⟨j,ji⟩)
  obtain ⟨_,m,bm,ph⟩ := ent.resolve_left (fun h => no h.1)
  obtain ⟨k',rk',km⟩ := freeSlotOrigin ph rm
  have eq := freeSlotUnique p.nats p.ladders p.bank.spaced p.bank.words rk' rk
  subst k'
  obtain ⟨v,kv,sb⟩ := (bm.2 k M₀).mp km
  exact ⟨v,((e₀.2 k v).mp kv).2,(typed g₀ kv).2,sb⟩

theorem ReadPair.localMasks (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D')
    {b i j F₀ F₁ k l r s V₀ V₁ M₀ M₁ : V}
    (bi : val f b i) (ji : succ j i)
    (jf : val J j F₀) (jf' : val J' j F₁) (iv : val D i V₀) (iv' : val D' i V₁)
    (rk : FreeSlot a L W i r k) (sl : FreeSlot a L W i s l)
    (rm : val V₀ r M₀) (sm : val V₁ s M₁)
    (prior : PriorLinks w a L W E S E' d z t t' X I Y I' f J J' b) :
    LocalTest S E' d z t t' X I Y I' b k l (PairedMasks E j F₀ F₁ M₀ M₁) := by
  have h := p.bank
  have hw := p.nats
  have ha := p.height
  have lad := p.ladders
  have tw := p.rows
  have free := p.free
  have hd := leOrd ha free.bounds.2.2
  have bd := (typed free.order.dom bi).1
  have ov := leOrd ha free.bounds.2.1
  have gf := h.typedAt p.left.eval jf
  have gf' := h.typedAt p.right.eval jf'
  have zz := p.zero.2
  by_cases zb : void b
  · have eb := emptyEq H zb zz
    subst b
    have ei := unique free.order.dom bi (free.order.zero H ov hd free.bounds.1 zz)
    subst i
    have ju := succMem ji
    have jv := ov.1 u free.bounds.1 j ju
    have ja : le j a := .inl (subOfLe ha free.bounds.2.1 j jv)
    have jt := (p.before H j ju F₀).mp jf
    have jt' := (p.swap.before H j ju F₁).mp jf'
    have ef := unique ((h.eval D₀ T).mp p.anchor).2.1 jt' jt
    subst F₁
    obtain ⟨x,kx,gx,sx⟩ := p.firstBits H bi ji iv rk rm
    obtain ⟨y,ly,gy,sy⟩ := p.swap.firstBits H bi ji iv' sl sm
    have maskEq := (bitSupportExact H gx gy sx sy).trans
      (kx.kernel H ly p.left.letters p.right.letters p.inner (.inl bd) zz p.reserve)
    have sw := (typed (((h.raw D).mp (typed h.family p.left.eval).1).successor u j V₀ iv ji) rm).2
    have sw' := (typed (((h.raw D').mp (typed h.family p.right.eval).1).successor u j V₁ iv' ji) sm).2
    constructor
    · intro pair'
      exact ⟨maskEq.mp (maskEquality H gf (p.good j F₀ jt) sw sw' pair'.1 pair'.2),
        fun ⟨⟨c,cz⟩,_⟩ => (zz c (succMem cz)).elim,fun ⟨⟨c,cz⟩,_⟩ => (zz c (succMem cz)).elim⟩
    · intro _ eq
      have eM := maskEq.mpr eq
      subst M₁
      have same : SelectedMatch E j M₀ M₀ F₀ F₀ := fun m x ms mx =>
        ⟨m,x,ms,mx,(towerEquiv H tw lad ha ja).1 x (typed gf mx).2⟩
      exact ⟨same,same⟩
  by_cases next : ∃ c, succ c b
  · obtain ⟨c,cb⟩ := next
    obtain ⟨j',ji',cj⟩ := free.order.next H ov hd free.bounds.1 bi cb
    have ej := succUniq H ji' ji
    subst j'
    have masks := p.atSuccessor H bi cb ji iv
    have masks' := p.swap.atSuccessor H bi cb ji iv'
    have old := prior c (succMem cb)
    exact testFreeMasks H hw lad h.spaced h.words hd free.ladder' p.inner p.left.letters
      p.right.letters (.inl bd) cb gf gf' (old.1 j F₀ F₁ cj jf jf')
      (masks.read hw lad h.spaced h.words rk rm) (masks'.read hw lad h.spaced h.words sl sm)
      (old.2 j F₁ F₀ cj jf' jf) p.zero.1 zz
  exact ((free.order.limit H ov hd free.bounds.1 bi ⟨zb,next⟩).2 ⟨j,ji⟩).elim

end IU4102.Native
