import IU4102OffsetDigit
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


theorem FixedBank.offsetDigitSource (H : ZF V)
    {w a L W C E P A G K M X B u i T d F₀ D k l b x n r j : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (hw : omega w) (lad : ladder w a L) (ia : i ∈ a) (li : lim i)
    (route : HighOffset w L u i d F₀) (dx : D ∈ X) (nl : val F₀ n l)
    (loc : Located w L W i D k n r j) (lb : rel L d l b)
    (digit : OffsetDigit w L W A u i T d F₀ D k l x) :
    OffsetLift w L A u T r b D j x := by
  obtain ⟨b',lb',⟨no,_⟩|⟨n',r',j',nl',loc',lft⟩⟩ := digit
  · exact (no ⟨n,nl⟩).elim
  · have en := route.injective n' n l nl' nl
    have eb := ladderRankUnique lad lb' lb
    subst n'; subst b'
    obtain ⟨er,ej⟩ := h.locationUnique H hw lad ia li dx loc' loc
    subst r'; subst j'
    exact lft

theorem FixedBank.offsetPathKernel (H : ZF V)
    {w a L W C E Q P A G K M X B Z u i T d F₀ D U J J' f g k k' x y p q : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (hist : OffsetHistory w Z C B E u i T)
    (ia : i ∈ a) (li : lim i) (da : d ∈ a) (ld : lim d)
    (route : HighOffset w L u i d F₀)
    (dj : val B D J) (uj : val B U J') (jf : val J i f) (jg : val J' i g)
    (kx : val f k x) (ky : val g k' y) (cp : row C d p) (cq : row C d q)
    (op : OffsetPath w L W A u i T d F₀ D k p) (oq : OffsetPath w L W A u i T d F₀ U k' q) :
    rel E i x y ↔ rel E d p q := by
  have cx := (typed (h.typedAt dj jf) kx).2
  have cy := (typed (h.typedAt uj jg) ky).2
  have rung {n l r b x' y' p' q' : V} (nl : val F₀ n l)
      (nr : rel L i n r) (lb : rel L d l b) (nx : val x n x') (ny : val y n y')
      (lp : val p l p') (lq : val q l q') : rel E r x' y' ↔ rel E b p' q' := by
    obtain ⟨r',j,g₁,loc,nr',jg₁,jx,_⟩ := h.locateRung H ia li dj jf kx nx
    obtain ⟨s,t,g₂,loc',ns,jg₂,ty,_⟩ := h.locateRung H ia li uj jg ky ny
    have er := ladderRankUnique lad nr' nr
    have es := ladderRankUnique lad ns nr
    subst r'; subst s
    obtain ⟨c,tc,cb⟩ := route.high n l r b nl nr lb
    have ba : le b a := .inl (ha.1 d da b (ladderRankBelow lad lb))
    exact h.offsetLiftKernel H hw ha lad tw hist tc cb ba dj uj jg₁ jg₂ jx ty
      (h.offsetDigitSource H hw lad ia li route (typed h.family dj).1 nl loc lb ((op.2 l p').mp lp).2)
      (h.offsetDigitSource H hw lad ia li route (typed h.family uj).1 nl loc' lb ((oq.2 l q').mp lq).2)
  rw [limitValueKernel H tw (.inl ia) li cx cy,limitValueKernel H tw (.inl da) ld cp cq]
  constructor
  · intro eq l b p' q' lb lp lq
    by_cases active : ∃ n, val F₀ n l
    · obtain ⟨n,nl⟩ := active
      have nd := (h.layout.omegaSlots i ia li n).mpr (typed route.slots nl).1
      obtain ⟨x',nx⟩ := total ((limitDiagramRow tw (.inl ia) li x).mp cx).1 nd
      obtain ⟨y',ny⟩ := total ((limitDiagramRow tw (.inl ia) li y).mp cy).1 nd
      obtain ⟨r,nr⟩ := nd
      exact (rung nl nr lb nx ny lp lq).mp (eq n r x' y' nr nx ny)
    · have blank {D k v : V} (dig : OffsetDigit w L W A u i T d F₀ D k l v) : val A b v := by
        obtain ⟨b',lb',⟨_,bv⟩|⟨n,_,_,nl,_⟩⟩ := dig
        · exact (ladderRankUnique lad lb' lb) ▸ bv
        · exact (active ⟨n,nl⟩).elim
      have bp := blank ((op.2 l p').mp lp).2
      have e := unique h.defaults (blank ((oq.2 l q').mp lq).2) bp
      subst q'
      exact (towerEquiv H tw lad ha (typed h.defaults bp).1).1 p' (h.codes b p' bp)
  · intro eq n r x' y' nr nx ny
    obtain ⟨l,nl⟩ := total route.slots ((h.layout.omegaSlots i ia li n).mp ⟨r,nr⟩)
    have lw := (typed route.slots nl).2
    obtain ⟨b,lb⟩ := (h.layout.omegaSlots d da ld l).mpr lw
    obtain ⟨p',lp⟩ := total op.1 lw
    obtain ⟨q',lq⟩ := total oq.1 lw
    exact (rung nl nr lb nx ny lp lq).mpr (eq l b p' q' lb lp lq)

end IU4102.Native
