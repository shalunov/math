import IU4102FreeRungMask
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D' : V}

theorem ReadPair.oldRung (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D')
    {i m r q q' K₀ b k l : V} (ia : i ∈ a) (li : lim i) (mr : rel L i m r) (ru : r ∈ u)
    (rt : FreeRoute w L u i K₀) (path : FreePath w S X I b K₀ z k q)
    (path' : FreePath w S Y I' b K₀ z l q') :
    RawMaskAgreeAt w L W E D D' J J' i q q' m := by
  have h := p.bank
  have hw := p.nats
  have ha := p.height
  have lad := p.ladders
  have tw := p.rows
  have free := p.free
  have oi := ordMember ha ia
  have ri := ladderRankBelow lad mr
  have ra := ha.1 i ia r ri
  have mw := (h.layout.omegaSlots i ia li m).mp ⟨r,mr⟩
  obtain ⟨j,mj⟩ := total path.1 mw
  obtain ⟨s,sw,⟨t₀,wrd,_,⟨ell,ew,se,pt⟩,rw,ts⟩,_⟩ := p.location H ia li path.1 mr mj
  obtain ⟨t₁,pt'⟩ := pastExists H q' ell
  have et : t₀ = t₁ := by
    apply pastEqualityFromValues H pt pt'
    intro n ne x
    have nw := (omegaOrd H hw).1 ell ew n ne
    have no : ¬ ∃ j, val K₀ j n := by
      rintro ⟨j,jn⟩
      have ur : u ∈ r := by
        rcases (se n).mp ne with nm|rfl
        · obtain ⟨r',nr⟩ := (h.layout.omegaSlots i ia li n).mpr nw
          exact (ordMember oi ri).1 r' (ladderStrict lad mr nr nm) u (rt.after lad oi jn nr)
        · exact rt.after lad oi jn mr
      exact noSelfMem H r ((ordMember oi ri).1 u ur r ru)
    obtain ⟨d,nd⟩ := total path.1 nw
    obtain ⟨d',nd'⟩ := total path'.1 nw
    have ed := path.blank nd (.inr no)
    have ed' := path'.blank nd' (.inr no)
    subst d; subst d'
    exact ⟨fun nx => (path.blank nx (.inr no)).symm ▸ nd',
      fun nx => (path'.blank nx (.inr no)).symm ▸ nd⟩
  subst t₁
  obtain ⟨y,yr⟩ := tripleRankIsSucc H hw p.zero.2 (p.triple i m r mr)
  have ya := ha.1 r ra y (succMem yr)
  have yu := (ordMember ha (subOfLe ha free.bounds.2.1 u free.bounds.1)).1 r ru y (succMem yr)
  obtain ⟨dx,ev⟩ := (h.eval D J).mp p.left.eval
  have rd := (h.raw D).mp dx
  obtain ⟨V₀,iv⟩ := total rd.family ra
  have iv' := (p.right.data.initial ha free r ru V₀).mpr ((p.left.data.initial ha free r ru V₀).mp iv)
  obtain ⟨F₀,jf⟩ := total ev.1 ya
  have jf' := (p.swap.before H y yu F₀).mpr ((p.before H y yu F₀).mp jf)
  obtain ⟨M₀,sm⟩ := total (rd.successor r y V₀ iv yr) sw
  have same : SelectedMatch E y M₀ M₀ F₀ F₀ := fun n x nm nx =>
    ⟨n,x,nm,nx,(towerEquiv H tw lad ha (.inl ya)).1 x (typed (h.typedAt p.left.eval jf) nx).2⟩
  exact ⟨r,y,s,s,V₀,V₀,F₀,F₀,M₀,M₀,yr,⟨t₀,wrd,mr,⟨ell,ew,se,pt⟩,rw,ts⟩,
    ⟨t₀,wrd,mr,⟨ell,ew,se,pt'⟩,rw,ts⟩,iv,iv',jf,jf',sm,sm,same,same⟩


end IU4102.Native
