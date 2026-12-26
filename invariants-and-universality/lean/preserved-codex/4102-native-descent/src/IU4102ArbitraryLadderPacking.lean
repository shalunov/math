import IU4102RawPrefixSplice
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem anyTopLadderAbove (H : ZF V) {w a L : V} (ha : ord a) (la : lim a)
    (lad : ladder w a L) :
    ∀ t, t ∈ a → ∃ k r, rel L a k r ∧ t ∈ r := by
  obtain ⟨f,af⟩ := total lad.1 (x := a) ⟨.inr rfl,la⟩
  intro t ta
  rcases lad.2 a f af with id'|cof
  · obtain ⟨r,tr⟩ := adjunction H t t
    have ra := succStaysInLimit H ha la ta tr
    exact ⟨r,r,⟨f,af,id'.2 r ra⟩,succMem tr⟩
  · obtain ⟨k,r,kr,tr⟩ := cof.2.2 t ta
    exact ⟨k,r,⟨f,af,kr⟩,tr⟩

theorem topLadderCoordinateCarrier (H : ZF V) {w a L : V}
    (hw : omega w) (ha : ord a) (la : lim a) (lad : ladder w a L) (ca : emb (el a) (el w)) :
    ∃ D, ord D ∧ (∀ n, n ∈ D ↔ LadderDomain L a n) ∧ emb (el D) (el w) ∧
      (∃ d, d ∈ D) ∧ ∀ d, d ∈ D → ∃ k, k ∈ D ∧ d ∈ k := by
  obtain ⟨f,fL⟩ := total lad.1 (x := a) ⟨.inr rfl,la⟩
  have domain {D : V} (g : maps f D a) :
      ∀ n, n ∈ D ↔ LadderDomain L a n := by
    intro n
    refine ⟨?_,?_⟩
    · intro nd
      obtain ⟨r,nr⟩ := total g nd
      exact ⟨r,f,fL,nr⟩
    · rintro ⟨r,f',fL',nr⟩
      exact (typed g ((unique lad.1 fL' fL) ▸ nr)).1
  rcases lad.2 a f fL with id'|cof
  · have ne : ∃ d, d ∈ a := Classical.byContradiction fun no => la.1 (fun d h => no ⟨d,h⟩)
    refine ⟨a,ha,domain id'.1,ca,ne,?_⟩
    intro d da
    obtain ⟨k,s⟩ := adjunction H d d
    exact ⟨k,succStaysInLimit H ha la da s,succMem s⟩
  · obtain ⟨I,gI,eI⟩ := idGraph H ⟨w,fun _ => Iff.rfl⟩ (fun _ h => h)
    obtain ⟨z,zw,_⟩ := hw.1.1
    refine ⟨w,omegaOrd H hw,domain cof.1,⟨I,gI,?_⟩,⟨z,zw⟩,?_⟩
    · intro r t d rd td
      exact (((eI r d).mp rd).2).symm.trans ((eI t d).mp td).2
    · intro n nw
      obtain ⟨k,kw,s⟩ := hw.1.2 n nw
      exact ⟨k,kw,succMem s⟩

theorem legalMessageSlotInAnyOrdinal (H : ZF V) {w a L M D d n R : V}
    (hw : omega w) (ha : ord a) (la : lim a) (lad : ladder w a L)
    (oD : ord D) (dom : ∀ n, n ∈ D ↔ LadderDomain L a n)
    (later : ∀ d, d ∈ D → ∃ k, k ∈ D ∧ d ∈ k)
    (gM : maps M w a) (dw : d ∈ D) (nw : n ∈ w) (gR : maps R n D) :
    ∃ k, k ∈ D ∧ LegalMessageSlot L a M d n R k := by
  obtain ⟨b,bb⟩ := finiteMapBound H hw oD dw nw gR
  obtain ⟨t,nt⟩ := total gM nw
  obtain ⟨j,r,jr,tr⟩ := anyTopLadderAbove H ha la lad t (typed gM nt).2
  have jd := (dom j).mpr ⟨r,jr⟩
  obtain ⟨s,sw,bs,js⟩ := upperPair H oD bb.1 jd
  obtain ⟨v,vw,dv,sv⟩ := upperPair H oD dw sw
  obtain ⟨k,kw,vk⟩ := later v vw
  have lift' (i : V) (iv : le i v) : i ∈ k := iv.elim
    (fun h => (ordMember oD kw).1 v vk i h) (fun e => e.symm ▸ vk)
  have dk := lift' d (leOfSub H (ordMember oD dw) (ordMember oD vw) dv)
  have sk := lift' s (leOfSub H (ordMember oD sw) (ordMember oD vw) sv)
  have bk := (leOfSub H (ordMember oD bb.1) (ordMember oD sw) bs).elim
    (fun e => (ordMember oD kw).1 s sk b e) (fun e => e.symm ▸ sk)
  have jk := (leOfSub H (ordMember oD jd) (ordMember oD sw) js).elim
    (fun e => (ordMember oD kw).1 s sk j e) (fun e => e.symm ▸ sk)
  obtain ⟨u,ku⟩ := (dom k).mp kw
  refine ⟨k,kw,dk,?_,?_⟩
  · intro t' nt'
    have e := unique gM nt' nt
    subst t'
    have ru := ladderStrict lad ku jr jk
    exact ⟨u,ku,.inl ((ordMember ha (ladderRankBelow lad ku)).1 r ru t tr)⟩
  · intro m y my
    exact (bb.2 m y (typed gR my).1 my).elim
      (fun e => (ordMember oD kw).1 b bk y e) (fun e => e.symm ▸ bk)

theorem actualAnyLadderMessageSlots (H : ZF V) {w a L M D d : V}
    (hw : omega w) (ha : ord a) (la : lim a) (lad : ladder w a L)
    (oD : ord D) (dom : ∀ n, n ∈ D ↔ LadderDomain L a n)
    (later : ∀ d, d ∈ D → ∃ k, k ∈ D ∧ d ∈ k)
    (gM : maps M w a) (dw : d ∈ D) :
    ∃ K, maps K w D ∧ inj K ∧
      ∀ n k, val K n k → ∀ t, val M n t → ∃ r, rel L a k r ∧ le t r := by
  obtain ⟨K,hK,rec⟩ := play H (omegaOrd H hw) (fun n R k => firstOn D (LegalMessageSlot L a M d n R) k)
    (firstMessageSlotF 3 4 5 6 7 2 1 0)
    (push D (push L (push a (push M fun _ => d))))
    (by intros; simp only [firstMessageSlotS,push]) (by
      intro n nw R gR
      obtain ⟨k,hk⟩ := firstExists H oD (LegalMessageSlot L a M d n R)
        (legalMessageSlotF 1 2 3 4 5 6 0) (push L (push a (push M (push d (push n fun _ => R)))))
        (by intros; simp only [legalMessageSlotS,push])
        (legalMessageSlotInAnyOrdinal H hw ha la lad oD dom later gM dw nw gR)
      exact ⟨k,hk.1,fun q _ => ⟨fun h => firstUnique H oD h hk,fun e => e.symm ▸ hk⟩⟩)
  have strict (n m k l : V) (nk : val K n k) (ml : val K m l) (nm : n ∈ m) : k ∈ l := by
    obtain ⟨R,r⟩ := pastExists H K m
    exact (rec m (typed hK ml).1 R r l ml).2.1.2.2 n k ((valPast r).mpr ⟨nm,nk⟩)
  refine ⟨K,hK,?_,?_⟩
  · intro n m k nk mk
    rcases comparable H (omegaOrd H hw) (typed hK nk).1 (typed hK mk).1 with (e|e)|e
    · exact (noSelfMem H k (strict n m k k nk mk e)).elim
    · exact e
    · exact (noSelfMem H k (strict m n k k mk nk e)).elim
  · intro n k nk t nt
    obtain ⟨R,r⟩ := pastExists H K n
    exact (rec n (typed hK nk).1 R r k nk).2.1.2.1 t nt

end IU4102.Native
