import IU4102FreePlain
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D' : V}

theorem ReadPair.limitInfo (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D')
    {i F₀ k x : V} (ia : i ∈ a) (li : lim i) (jf : val J i F₀) (kx : val F₀ k x) :
    ∃ R raw q, past J i R ∧ val D i raw ∧ val raw k q ∧ PathOutput w L W R i q x := by
  obtain ⟨R,pr,_,step⟩ := ((p.bank.eval D J).mp p.left.eval).2.2 i F₀ ia jf
  rcases step with ⟨eq,_⟩|⟨_,⟨zi,_⟩|⟨j,ji,_⟩|⟨_,raw,iv,out⟩⟩
  · exact (noSelfMem H a (eq ▸ ia)).elim
  · exact (li.1 zi).elim
  · exact (li.2 ⟨j,ji⟩).elim
  · obtain ⟨q,kq,oq⟩ := ((out.2 k x).mp kx).2
    exact ⟨R,raw,q,pr,iv,kq,oq⟩

theorem ReadPair.firstLimit (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D')
    {i F₀ F₁ : V} (bi : val f z i) (jf : val J i F₀) (jf' : val J' i F₁)
    (li : lim i) : LetterLink w a L W E S E' d z t t' X I Y I' z i F₀ F₁ := by
  have h := p.bank
  have hw := p.nats
  have ha := p.height
  have lad := p.ladders
  have tw := p.rows
  have free := p.free
  have hd := leOrd ha free.bounds.2.2
  have ei := unique free.order.dom bi
    (free.order.zero H (leOrd ha free.bounds.2.1) hd free.bounds.1 p.zero.2)
  subst i
  have ia := subOfLe ha free.bounds.2.1 u free.bounds.1
  apply p.plain H bi jf jf' li.2 (fun ⟨j,jz⟩ => p.zero.2 j (succMem jz))
  intro k l x y kx ly
  obtain ⟨R,r,q,pr,iv,kq,oq⟩ := p.limitInfo H ia li jf kx
  obtain ⟨R',s,q',pr',iv',lq,oq'⟩ := p.swap.limitInfo H ia li jf' ly
  obtain ⟨gr,fr⟩ := p.firstPlain H bi li.2 iv
  obtain ⟨gs,fs⟩ := p.swap.firstPlain H bi li.2 iv'
  obtain ⟨R₀,pt⟩ := pastExists H T u
  have e₀ := pastEqualityFromValues H pr pt (p.before H)
  subst R₀
  have e₁ := pastEqualityFromValues H pr' pt (p.swap.before H)
  subst R'
  have rp := evaluationPast ha ia ((h.eval D₀ T).mp p.anchor).2 pt
  have ker := fixedLimitPathExact H hw ha lad tw ia li rp.family rp.typedRows h.words
    (h.layout.omegaSlots u ia li) (fun _ j m _ jm => p.good j m ((valPast pt).mp jm).2)
    (typed (realRosterPaths H hw gr) kq).2 (typed (realRosterPaths H hw gs) lq).2 oq oq'
  have test := FreeReal.kernel H ((fr.2 k q).mp kq).2 ((fs.2 l q').mp lq).2
    p.left.letters p.right.letters p.inner (.inl (typed free.order.dom bi).1) p.zero.2 p.reserve
  exact ⟨(ker.trans test).mp,fun _ => (ker.trans test).mpr⟩

theorem ReadPair.limitPath (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D')
    {b i F₀ k x K₀ : V} (bi : val f b i) (lb : lim b) (li : lim i)
    (rt : FreeRoute w L u i K₀) (jf : val J i F₀) (kx : val F₀ k x) :
    ∃ R q, past J i R ∧ FreePath w S X I b K₀ z k q ∧ PathOutput w L W R i q x := by
  have ia := subOfLe p.height p.free.bounds.2.1 i (typed p.free.order.dom bi).2.1
  obtain ⟨R,r,q,pr,iv,kq,oq⟩ := p.limitInfo H ia li jf kx
  rcases p.left.data.read H p.height p.free bi iv with ⟨zb,_⟩|⟨c,_,cb,_⟩|⟨_,K',rt',paths⟩
  · exact (lb.1 zb).elim
  · exact (lb.2 ⟨c,cb⟩).elim
  · have eq := rt'.uniqueRoute H p.nats p.ladders rt
    subst K'
    exact ⟨R,q,pr,((paths.2 k q).mp kq).2,oq⟩


end IU4102.Native
