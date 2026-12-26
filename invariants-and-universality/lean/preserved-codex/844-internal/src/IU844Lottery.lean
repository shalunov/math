import IU844Parity

/-!
A finite dyadic lottery is indexed by all bit strings of some internal length.
A table lists offers at each stage by integers and lists the support of each
offer by integers. Repetition of offers and of supported replies is allowed.
-/

namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c Y q τ coin D T n k l p V S A F I : M}
set_option maxHeartbeats 15500000

def MissWords (W L t J : M) : Prop :=
  ∀ s, s ∈ᵐ J ↔ s ∈ᵐ W ∧ ∃ U, App L s U ∧ ¬ t ∈ᵐ U

/-- Strictly fewer than a 2^(-n-2) fraction of the bit strings miss each point. -/
def Legal (w c n L : M) : Prop :=
  ∃ a b d m bits W N, Succ n a ∧ Succ a b ∧ d ∈ᵐ w ∧ NExpTwo b d ∧
    m ∈ᵐ w ∧ Two bits ∧ FuncSpace m bits W ∧ N ∈ᵐ w ∧ Equip W N ∧ Graph L W ∧
    (∀ s U, App L s U → Clopen w c U) ∧
    ∀ t, t ∈ᵐ c → ∃ J j r, MissWords W L t J ∧ j ∈ᵐ w ∧ Equip J j ∧ NMul d j r ∧ r ∈ᵐ N

def Support (L V : M) : Prop := ∃ s, App L s V
def Decode (T n k l V : M) : Prop :=
  ∃ a b, App T n a ∧ App a k b ∧ App b l V

def Listing (w T n k L : M) : Prop :=
  (∀ l, l ∈ᵐ w → ∃! V, Decode T n k l V) ∧
  (∀ V, Support L V ↔ ∃ l, l ∈ᵐ w ∧ Decode T n k l V)

def LotteryTable (w c T : M) : Prop :=
  ∀ n, n ∈ᵐ w →
    (∀ k, k ∈ᵐ w → ∃ L, Legal w c n L ∧ Listing w T n k L) ∧
    ∀ L, Legal w c n L → ∃ k, k ∈ᵐ w ∧ Listing w T n k L

def Round (D T p n V : M) : Prop :=
  ∃ i j k l, App D n i ∧ Succ i j ∧ App p i k ∧ App p j l ∧ Decode T n k l V

def Outcomes (w D T p S : M) : Prop :=
  Graph S w ∧ ∀ n V, App S n V → Round D T p n V

/-- Player I wins exactly when the limsup of the actual replies is small. -/
def LotteryPayoff (w c q τ D T A : M) : Prop :=
  ∀ p, p ∈ᵐ A ↔ Maps p w w ∧
    ∃ S B, Outcomes w D T p S ∧ Limsup w c S B ∧ Small q τ B

namespace FO
variable {α : Type} {x y z u : (α → M) → M}

theorem decode (T : M) (hx : TermD x) (hy : TermD y) (hz : TermD z) (hu : TermD u) :
    PredD (fun v => Decode T (x v) (y v) (z v) (u v)) := by
  unfold Decode
  inside

theorem round (D T : M) : Internal₃ (Round D T) := by
  intro α a b c ha hb hc
  unfold Round
  repeat' first | apply FO.decode | apply FO.succ | in_step

theorem outcomes (w D T : M) : Internal₂ (Outcomes w D T) := by
  intro α a b ha hb
  unfold Outcomes
  repeat' first | apply FO.graph | apply FO.round | in_step

theorem limsup (w c : M) : Internal₂ (Limsup w c) := by
  intro α a b ha hb
  unfold Limsup Sub
  inside

theorem small (q τ : M) : Internal₁ (Small q τ) := by
  intro α a ha
  unfold Small Image Null EmptySet
  inside

end FO

theorem LotteryTable.read (tb : LotteryTable w c T) (hn : n ∈ᵐ w)
    (hk : k ∈ᵐ w) (hl : l ∈ᵐ w) : ∃! V, Decode T n k l V := by
  obtain ⟨_,_,h⟩ := (tb n hn).1 k hk
  exact h.1 l hl

theorem LotteryTable.reply (tb : LotteryTable w c T) (hn : n ∈ᵐ w)
    (hk : k ∈ᵐ w) (hl : l ∈ᵐ w) (hv : Decode T n k l V) : Clopen w c V := by
  obtain ⟨L,legal,h⟩ := (tb n hn).1 k hk
  obtain ⟨s,hs⟩ := (h.2 V).2 ⟨l,hl,hv⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,op,_⟩ := legal
  exact op s V hs

theorem LotteryTable.outcomes (tb : LotteryTable w c T) (zf : ZF M) (hw : Omega w)
    (hd : DoubleRun w D) (mp : Maps p w w) : ∃ S, Outcomes w D T p S := by
  have r : Internal₂ (Round D T p) := fun a b => FO.round D T (FO.const _) a b
  have total : ∀ i, i ∈ᵐ w → ∃! V, Round D T p i V := by
    intro i hi
    obtain ⟨j,hj⟩ := hd.1.1.total hi
    have jw := hd.1.2 i j hi hj
    obtain ⟨u,s,uw⟩ := hw.1.2 j jw
    obtain ⟨a,ha⟩ := mp.1.total jw
    obtain ⟨b,hb⟩ := mp.1.total uw
    obtain ⟨V,hv,un⟩ := tb.read hi (mp.2 j a jw ha) (mp.2 u b uw hb)
    refine ⟨V,⟨j,u,a,b,hj,s,ha,hb,hv⟩,?_⟩
    rintro U ⟨j',u',a',b',e1,e2,e3,e4,hU⟩
    obtain rfl := hd.1.1.unique hj e1
    obtain rfl := zf.succUnique s e2
    obtain rfl := mp.1.unique ha e3
    obtain rfl := mp.1.unique hb e4
    exact un U hU
  obtain ⟨S,g,h⟩ := zf.graphOf (Round D T p) w r total
  exact ⟨S,g,fun i V a => ((h i V).1 a).2⟩

theorem ZF.limsup (zf : ZF M) (w c S : M) : ∃ A, Limsup w c S A := by
  apply zf.sep (fun t => ∀ j, j ∈ᵐ w →
    ∃ i V, i ∈ᵐ w ∧ Sub j i ∧ App S i V ∧ t ∈ᵐ V) c
  unfold Sub
  inside

theorem AD.lottery (ad : AD w) (zf : ZF M) (c q τ D T : M) :
    ∃ A, LotteryPayoff w c q τ D T A ∧
      ((∃ I, Wins w A I True) ∨ ∃ II, Wins w A II False) := by
  obtain ⟨W,ws⟩ := zf.mapsSpace w w
  obtain ⟨A,h⟩ := zf.sep (fun p =>
      ∃ S B, Outcomes w D T p S ∧ Limsup w c S B ∧ Small q τ B) W (by
    repeat' first | apply FO.outcomes | apply FO.limsup | apply FO.small | in_step)
  have pay : LotteryPayoff w c q τ D T A :=
    fun p => (h p).trans (and_congr_left fun _ => ws p)
  exact ⟨A,pay,ad A fun p hp => ((pay p).1 hp).1⟩

theorem full_notSmall (zf : ZF M) (hw : Omega w) (hq : Onto q c Y)
    (ht : FullProbability w Y τ) : ¬ Small q τ c := by
  rintro ⟨B,hB,hb⟩
  obtain rfl := zf.extSub (Image.subset hq.1 hB) (fun y hy => (hB y).2 (hq.2 y hy))
  exact ht.nonNull zf hw hb

/-- Pointwise specification of the miss relation of a sampler. -/
def MissSampler (w c D T I F : M) : Prop :=
  ∀ r, r ∈ᵐ c → ∃ p, Maps p w w ∧ Follows w I p True ∧
    ∀ n V t, n ∈ᵐ w → Round D T p n V → t ∈ᵐ c → ¬ t ∈ᵐ V →
      ∃ U, App F n U ∧ App U r t

theorem MissSampler.defeats (sample : MissSampler w c D T I F)
    (zf : ZF M) (hw : Omega w) (hq : Onto q c Y) (ht : FullProbability w Y τ)
    (hf : Fair w c coin) (hz : RawZero w c coin q τ)
    (op : ∀ i U, i ∈ᵐ w → App F i U → OpenSquare w c U)
    (budget : UniformTailBudget w c coin F) (pay : LotteryPayoff w c q τ D T A) :
    ¬ Wins w A I True := by
  intro win
  obtain ⟨r,B,hr,sb,read⟩ := infinitelySmall zf hw hf hz op budget
  obtain ⟨p,mp,follow,miss⟩ := sample r hr
  obtain ⟨_,H,E,oh,lim,se⟩ := (pay p).1 ((win.2 p mp follow).2 trivial)
  apply full_notSmall zf hw hq ht
  refine Small.union_cover zf hq.1 ht.1 sb se ?_
  intro t tc
  by_cases h : t ∈ᵐ E
  · exact .inr h
  left
  refine (read t).2 ⟨tc,fun n hn => ?_⟩
  by_contra no
  apply h
  refine (lim t).2 ⟨tc,fun i hi => ?_⟩
  have big : ∃ j, j ∈ᵐ w ∧ Sub i j ∧ Sub n j := by
    rcases zf.comparable hw hi hn with a|a
    · exact ⟨n,hn,a,.refl _⟩
    · exact ⟨i,hi,.refl _,a⟩
  obtain ⟨j,hj,le,le'⟩ := big
  obtain ⟨V,hv⟩ := oh.1.total hj
  refine ⟨j,V,hj,le,hv,?_⟩
  by_contra nt
  obtain ⟨U,hu,hit⟩ := miss j V t hj (oh.2 j V hv) tc nt
  exact no ⟨j,U,hj,le',hu,hit⟩

end IU844
