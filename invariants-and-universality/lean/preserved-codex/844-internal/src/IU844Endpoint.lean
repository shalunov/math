import IU844Scripts
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b q τ B A g D F r t p i j n k x d m H code coin S Z s : M}
set_option maxHeartbeats 29000000
set_option maxRecDepth 7000

def DemandAt (w S D n s r x : M) : Prop :=
  ∃ F p i, Maps F w w ∧ PrefixEq s F n ∧ Maps p w w ∧ Follows w S p True ∧
    Answers w D p F r ∧ App D n i ∧ App p i x

def Endpoint (w c S D n s e : M) : Prop :=
  n ∈ᵐ e ∧ ∀ r x, r ∈ᵐ c → DemandAt w S D n s r x → x ∈ᵐ e

theorem FO.demandAt (w S D : M) : Internal₄ (DemandAt w S D) := by
  intro α n s r x hn hs hr hx
  unfold DemandAt
  repeat' first | apply FO.answers | apply FO.follows | apply FO.maps | apply FO.pref | in_step

theorem FO.endpoint (w c S D : M) : Internal₃ (Endpoint w c S D) := by
  intro α n s e hn hs he
  unfold Endpoint
  repeat' first | apply FO.demandAt | in_step

theorem Wins.endpoint (win : Wins w Z S True) (zf : ZF M) (hw : Omega w)
    (hc : Cantor w c) (hd : DoubleRun w D) (nw : n ∈ᵐ w) (ms : Maps s n w) :
    ∃ e, e ∈ᵐ w ∧ Endpoint w c S D n s e := by
  have dr : Internal₂ (DemandAt w S D n s) :=
    fun hr hx => FO.demandAt w S D (FO.const _) (FO.const _) hr hx
  obtain ⟨F,mf,sf⟩ := zf.extendNat hw ms nw
  obtain ⟨i,di⟩ := hd.1.1.total nw
  have iw := hd.1.2 n i nw di
  obtain ⟨b,tb,cb⟩ := hc
  have lb : LocallyBounded w c (DemandAt w S D n s) := by
    intro r rc
    have mr := ((cb r).1 rc).widen (tb.sub zf hw)
    obtain ⟨p,mp,fp,a⟩ := win.send zf hw hd mf mr
    obtain ⟨x,px⟩ := mp.1.total iw
    obtain ⟨d,sd,dw⟩ := hw.1.2 x (mp.2 i x iw px)
    refine ⟨n,d,nw,dw,?_⟩
    rintro t y tc rt ⟨G,u,l,mg,sg,mu,fu,b',dl,uy⟩
    obtain rfl := hd.1.1.unique di dl
    have eq := a.before b' zf hw hd win mp mu fp fu mf mg mr
      (((cb t).1 tc).widen (tb.sub zf hw)) di (sf.symm.trans sg) rt
    exact mp.1.unique px ((eq y).2 uy) ▸ sd.mem
  obtain ⟨j,jw,bd⟩ := lb.uniform zf hw ⟨b,tb,cb⟩ dr
  obtain ⟨k,sk,kw⟩ := hw.1.2 n nw
  obtain ⟨e,ew,je,ke⟩ := zf.upper hw jw kw
  exact ⟨e,ew,ke n sk.mem,fun r x rc demand => je x (bd r x rc demand)⟩

/-- All endpoints can be fixed before choosing the real, even for a strategy
that reads the entire previous history. -/
theorem Wins.endpoints (win : Wins w Z S True) (zf : ZF M) (hw : Omega w)
    (hc : Cantor w c) (hd : DoubleRun w D) :
    ∃ F, Maps F w w ∧ ∀ r p, r ∈ᵐ c → Maps p w w → Follows w S p True →
      Answers w D p F r → Clears D p F := by
  obtain ⟨F,mf,pick⟩ := zf.selectRun hw (FO.endpoint w c S D)
  refine ⟨F,mf,?_⟩
  intro r p rc mp fp ans n i e x di px fe
  have nw := hd.1.1.domain di
  obtain ⟨s,ms,eq⟩ := zf.initial mf (zf.natSub hw nw)
  have ep := pick n s e nw ms eq fe (win.endpoint zf hw hc hd nw ms)
  exact ⟨ep.1,ep.2 r x rc ⟨F,p,i,mf,eq,mp,fp,ans,di,px⟩⟩

theorem AD.sparseSecond (ad : AD w) (zf : ZF M) (hw : Omega w) (hc : Cantor w c)
    (hf : Fair w c coin) (hd : DoubleRun w D) (inj : InjectiveGraph code)
    (hz : RawZero w c coin q τ) (dom : Outside w c B A)
    (read : ReadsAll w B A g) (cont : ContinuousRead w A g) :
    ∃ Z S, SparsePayoff w c q τ A g D code Z ∧ Wins w Z S False := by
  obtain ⟨Z,pay,det⟩ := ad.sparseGame zf c q τ A g D code
  rcases det with ⟨S,win⟩|⟨S,win⟩
  · obtain ⟨F,mf,ep⟩ := win.endpoints zf hw hc hd
    obtain ⟨r,rc,st⟩ := mf.settle zf hw hc hf hd inj hz dom read cont
    obtain ⟨b,tb,cb⟩ := hc
    obtain ⟨p,mp,fl,ans⟩ := win.send zf hw hd mf (((cb r).1 rc).widen (tb.sub zf hw))
    exact False.elim (((pay p).1 ((win.2 p mp fl).2 trivial)).2
      ⟨F,r,mf,rc,ans,ep r p rc mp fl ans,st⟩)
  · exact ⟨Z,S,pay,win⟩
end IU844
