import IU844Project

import IU844Matrix

/-! The internal lottery argument and its precise §8.4.2 dependency. -/

namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c coin Y q τ D T S code B g h A H r I : M} {G : M → M → M → Prop}
set_option maxHeartbeats 22500000
set_option maxRecDepth 6200

theorem Wins.not_first (win : Wins w A I True) (zf : ZF M) (hw : Omega w)
    (hc : Cantor w c) (hf : Fair w c coin)
    (hq : CountableQuotient w c Y q) (ht : FullProbability w Y τ)
    (zero : RawZero w c coin q τ) (hd : DoubleRun w D)
    (tb : LotteryTable w c T) (src : Source w c T G)
    (pay : LotteryPayoff w c q τ D T A) : False := by
  obtain ⟨b,b2,cb⟩ := hc
  obtain ⟨P,sample⟩ := src.samples zf hw hd b2 cb win
  obtain ⟨F,mf⟩ := zf.missLevels w c D T P
  have op : ∀ n U, n ∈ᵐ w → App F n U → OpenSquare w c U :=
    fun _ _ hn hu => mf.open_square sample src zf hw hd b2 cb win tb hn hu
  have single : SingleBudget w c coin F := by
    intro n U t hn fu tc
    obtain ⟨j,sj,jw⟩ := hw.1.2 n hn
    obtain ⟨_,d,_,_,dy⟩ := hf.2 j t jw tc
    obtain ⟨V,hV⟩ := zf.sep (fun r => App U r t) c (by inside)
    obtain ⟨E,be,law⟩ := hf.1.1
    obtain ⟨a,app⟩ := law.2.1.total (be.2.1 V ((op n U hn fu).open_horizontal tc hV))
    refine ⟨j,V,a,d,sj,hV,app,dy,?_⟩
    obtain ⟨i,di⟩ := hd.1.1.total hn
    have e : Experiment w c b D T I P n i G :=
      ⟨zf,hw,b2,cb,hd,tb,⟨A,win⟩,src,sample,di⟩
    exact e.oneRound hf tc sj mf fu hV app dy
  exact (mf.sampler zf sample).defeats zf hw hq.1 ht hf zero op
    (single.geometric zf hw ⟨b,b2,cb⟩ hf mf.1) pay win

theorem Wins.sparseCase (win : Wins w A S False) (zf : ZF M) (hw : Omega w)
    (ad : AD w) (hc : Cantor w c) (hf : Fair w c coin)
    (hq : CountableQuotient w c Y q) (ht : FullProbability w Y τ)
    (zero : RawZero w c coin q τ) (hd : DoubleRun w D)
    (hh : Histories w H) (mc : Maps code H w) (inj : InjectiveGraph code)
    (tb : LotteryTable w c T) (pay : LotteryPayoff w c q τ D T A)
    (avoid : CompactAvoidance w c Y q) (no : ¬ HasPart w c Y q τ) :
    FailedDual w c := by
  rcases win.priceCase zf hw hd tb with pr|bad
  · obtain ⟨B,P,g,b,prot,dom,read,cont⟩ :=
      pr.separationRead zf hw ad hc hq ht hd hh mc inj avoid no
    obtain ⟨h,E,mh,ex,small⟩ :=
      ad.boundRead zf hw hc hf hq.1.1 ht.1 zero hd hh mc inj dom read cont
    exact False.elim (prot.defeats zf hw hq.1.1 ht.1 hd tb pay hh mc inj b dom read mh ex small win)
  · exact bad

/-- Under the compact-avoidance donor type, a counterexample has to produce an
actual failure of the finite word alternative. -/
theorem counterexample (clause : Clause842.{u}) (zf : ZF M)
    (hw : Omega w) (ad : AD w) (hc : Cantor w c) (hf : Fair w c coin)
    (hq : CountableQuotient w c Y q) (ht : FullProbability w Y τ)
    (zero : RawZero w c coin q τ) (no : ¬ HasPart w c Y q τ) :
    ∀ b, Two b → FuncSpace w b c → AtomicFailure w c b := by
  obtain ⟨D,hd⟩ := zf.doubleRun hw
  obtain ⟨H,hh⟩ := zf.histories hw
  obtain ⟨code,mc,inj⟩ := zf.historyCode hw hd hh
  obtain ⟨T,G,tb,src⟩ := hf.detailedTable zf hw hc hh mc inj
  obtain ⟨A,pay,det⟩ := ad.lottery zf c q τ D T
  rcases det with ⟨strat,win⟩|⟨strat,win⟩
  · exact False.elim (win.not_first zf hw hc hf hq ht zero hd tb src pay)
  · intro b tb2 cb
    exact (win.sparseCase zf hw ad hc hf hq ht zero hd hh mc inj tb pay
      (clause M zf w hw ad c hc Y q hq) no).atomic zf hw hf tb2 cb

/-- The lottery, sparse separation and finite minimax consumer. -/
theorem consumer : Consumer.{u} := by
  intro clause M inst zf w hw ad c hc coin fair Y q hq τ ht zero
  by_contra no
  obtain ⟨b,tb,cb⟩ := hc
  exact finite_matrix.excludes zf hw tb cb
    (counterexample clause zf hw ad ⟨b,tb,cb⟩ fair hq ht zero no b tb cb)

/-- The complete §8.4.4 implication, conditional only on the separately
owned compact avoidance clause. -/
theorem uni_pospart (clause : Clause842.{u}) (M : Type u) [L.Structure M] (zf : ZF M)
    (w : M) (hw : Omega w) (ad : AD w) (c : M) (hc : Cantor w c)
    (coin : M) (fair : Fair w c coin) (Y q : M) (hq : CountableQuotient w c Y q)
    (τ : M) (ht : FullProbability w Y τ) (zero : RawZero w c coin q τ) :
    HasPart w c Y q τ :=
  consumer clause M zf w hw ad c hc coin fair Y q hq τ ht zero

end IU844
