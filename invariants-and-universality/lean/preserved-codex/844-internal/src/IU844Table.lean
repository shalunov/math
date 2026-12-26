import IU844Array
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c D H code z o coin : M}
set_option maxHeartbeats 24500000
set_option maxRecDepth 4800

theorem FO.support : Internal₂ (M := M) Support := by
  intro α x y hx hy
  unfold Support
  inside

def Source (w c T : M) (G : M → M → M → Prop) : Prop :=
  Internal₃ G ∧ ∀ n k, n ∈ᵐ w → k ∈ᵐ w →
    (∃! L, G n k L) ∧ ∀ L, G n k L → Legal w c n L ∧ Listing w T n k L

/-- Every natural issued by either player is given a legal interpretation,
and all original finite lotteries and supported responses remain possible. -/
theorem Fair.detailedTable (hf : Fair w c coin) (zf : ZF M) (hw : Omega w) (hc : Cantor w c)
    (hist : Histories w H) (mc : Maps code H w) (inj : InjectiveGraph code) :
    ∃ T G, LotteryTable w c T ∧ Source w c T G := by
  obtain ⟨z,ez,zw⟩ := hw.1.1
  obtain ⟨o,so,_⟩ := hw.1.2 z zw
  let P := fun n => Canonical w (OfferName w c H code o) (Legal w c n)
  let Q := fun L => Canonical w (Name w c H code o) (Support L)
  let R := fun n k l v => ∃ L, P n k L ∧ Q L l v
  have dp : Internal₃ P := FO.canonical w (FO.offerName w c H code o) (FO.legal w c)
  have dq : Internal₃ Q := FO.canonical w (FO.name w c H code o) FO.support
  have dr : Internal₄ R := by
    intro α n k l v hn hk hl hv
    unfold R
    repeat' first | apply dp | apply dq | in_step
  have tp : ∀ n k, n ∈ᵐ w → ∃! L, P n k L := by
    intro n k hn
    obtain ⟨L,leg⟩ := hf.legal zf hw hn
    obtain ⟨i,hi,name⟩ := leg.number zf hw hc hf hist mc inj ez so
    have d : Internal₁ (Legal w c n) := fun hy => FO.legal w c (FO.const n) hy
    exact canonicalTotal zf hw (FO.offerName w c H code o) d ⟨i,L,hi,leg,name⟩
      (fun _ _ _ p q => p.unique q zf inj) k
  have tq : ∀ n L l, Legal w c n L → ∃! v, Q L l v := by
    intro n L l leg
    obtain ⟨V,sup⟩ := leg.support zf
    obtain ⟨i,hi,name⟩ := (leg.clopen sup).number zf hw hc hf hist mc inj ez so
    have d : Internal₁ (Support L) := fun hy => FO.support (FO.const L) hy
    exact canonicalTotal zf hw (FO.name w c H code o) d ⟨i,V,hi,sup,name⟩
      (fun _ _ _ p q => p.unique q zf inj) l
  have tr : ∀ n k l, n ∈ᵐ w → k ∈ᵐ w → l ∈ᵐ w → ∃! v, R n k l v := by
    intro n k l hn _ _
    obtain ⟨L,leg,un⟩ := tp n k hn
    obtain ⟨V,hv,uv⟩ := tq n L l leg.1
    refine ⟨V,⟨L,leg,hv⟩,?_⟩
    rintro U ⟨L',leg',hu⟩
    obtain rfl := un L' leg'
    exact uv U hu
  obtain ⟨T,rt⟩ := zf.array dr tr
  have listing : ∀ {n}, n ∈ᵐ w → ∀ k L, k ∈ᵐ w → P n k L → Listing w T n k L := by
    intro n hn k L hk pl
    constructor
    · intro l hl
      obtain ⟨V,hv,un⟩ := tr n k l hn hk hl
      exact ⟨V,(rt n k l V hn hk hl).2 hv,
        fun U hu => un U ((rt n k l U hn hk hl).1 hu)⟩
    · intro V
      constructor
      · intro sup
        obtain ⟨l,hl,name⟩ := (pl.1.clopen sup).number zf hw hc hf hist mc inj ez so
        exact ⟨l,hl,(rt n k l V hn hk hl).2 ⟨L,pl,sup,.inl name⟩⟩
      · rintro ⟨l,hl,dec⟩
        obtain ⟨L',leg',r⟩ := (rt n k l V hn hk hl).1 dec
        obtain rfl := (tp n k hn).unique pl leg'
        exact r.1
  refine ⟨T,P,?_,dp,fun n k hn hk => ⟨tp n k hn,fun L p => ⟨p.1,listing hn k L hk p⟩⟩⟩
  intro n hn
  constructor
  · intro k hk
    obtain ⟨L,pl,_⟩ := tp n k hn
    exact ⟨L,pl.1,listing hn k L hk pl⟩
  · intro L leg
    obtain ⟨k,hk,key⟩ := leg.number zf hw hc hf hist mc inj ez so
    exact ⟨k,hk,listing hn k L hk ⟨leg,.inl key⟩⟩

theorem Fair.table (hf : Fair w c coin) (zf : ZF M) (hw : Omega w) (hc : Cantor w c)
    (hist : Histories w H) (mc : Maps code H w) (inj : InjectiveGraph code) :
    ∃ T, LotteryTable w c T := by
  obtain ⟨T,_,tb,_⟩ := hf.detailedTable zf hw hc hist mc inj
  exact ⟨T,tb⟩

/-- The complete ordinary AD invocation on internal objects. -/
theorem AD.legalLottery (ad : AD w) (zf : ZF M) (hw : Omega w) (hc : Cantor w c)
    (hf : Fair w c coin) (q τ : M) :
    ∃ D H code T A, DoubleRun w D ∧ Histories w H ∧ Maps code H w ∧
      InjectiveGraph code ∧ LotteryTable w c T ∧ LotteryPayoff w c q τ D T A ∧
      ((∃ I, Wins w A I True) ∨ ∃ II, Wins w A II False) := by
  obtain ⟨D,hd⟩ := zf.doubleRun hw
  obtain ⟨H,hh⟩ := zf.histories hw
  obtain ⟨code,mc,inj⟩ := zf.historyCode hw hd hh
  obtain ⟨T,tb⟩ := hf.table zf hw hc hh mc inj
  obtain ⟨A,pay,det⟩ := ad.lottery zf c q τ D T
  exact ⟨D,H,code,T,A,hd,hh,mc,inj,tb,pay,det⟩

end IU844
