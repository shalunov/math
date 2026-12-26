import IU844Table

/-! The exact finite-price alternative at a history. No support contained
in the impossible set can be a legal lottery. -/
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c coin D T n S i s A P ε ρ : M}
set_option maxHeartbeats 16500000

def Impossible (w c D T S n s P : M) : Prop :=
  ∀ V, V ∈ᵐ P ↔ Clopen w c V ∧ ¬ Possible w D T S n s V

def Charges (w c ε P ρ : M) : Prop :=
  BorelProbability w c ρ ∧
    ∀ V, V ∈ᵐ P → ∃ x v o, App ρ V x ∧ RSum w x ε v ∧ UnitMass w o ∧ Sub v o

def OffersOnly (w c n P L : M) : Prop :=
  Legal w c n L ∧ ∀ V, Support L V → V ∈ᵐ P

theorem ZF.impossible (zf : ZF M) (w c D T S n s : M) :
    ∃ P, Impossible w c D T S n s P := by
  obtain ⟨B,hb⟩ := zf.power c
  obtain ⟨P,hp⟩ := zf.sep (fun V => Clopen w c V ∧ ¬ Possible w D T S n s V) B (by
    repeat' first | apply FO.clopen | apply FO.possible | in_step)
  exact ⟨P,fun V => (hp V).trans ⟨And.right,fun h => ⟨(hb V).2 h.1.1.1,h⟩⟩⟩

theorem Impossible.price (h : Impossible w c D T S n s P) (hc : Charges w c ε P ρ) :
    Price w c D T S n s ε ρ :=
  ⟨hc.1,fun V cl no => hc.2 V ((h V).2 ⟨cl,no⟩)⟩

theorem Impossible.noOffer (h : Impossible w c D T S n s P)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D)
    (tb : LotteryTable w c T) (win : Wins w A S False)
    (di : App D n i) (ms : Maps s i w) : ¬ ∃ L, OffersOnly w c n P L := by
  rintro ⟨L,leg,support⟩
  have hn := hd.1.1.domain di
  have iw := hd.1.2 n i hn di
  obtain ⟨k,hk,list⟩ := (tb n hn).2 L leg
  obtain ⟨j,sj,hj⟩ := hw.1.2 i iw
  obtain ⟨t,mt,eq,tk⟩ := zf.append ms sj hk
  obtain ⟨H,hh,mS⟩ := win.1
  have th := (hh t).2 ⟨j,hj,mt⟩
  obtain ⟨l,sl⟩ := mS.1.total th
  have lw := mS.2 t l th sl
  obtain ⟨V,dec,_⟩ := list.1 l lw
  have vp := support V ((list.2 V).2 ⟨l,lw,dec⟩)
  exact ((h V).1 vp).2 ⟨k,hk,i,j,t,l,di,sj,mt,eq,tk,sl,dec⟩

def FailedDual (w c : M) : Prop :=
  ∃ n P, n ∈ᵐ w ∧ (∀ U, U ∈ᵐ P → Clopen w c U) ∧
    (¬ ∃ L, OffersOnly w c n P L) ∧
    ∀ m ε, m ∈ᵐ w → Epsilon w m ε → Positive w ε → ¬ ∃ ρ, Charges w c ε P ρ

theorem Wins.priceCase (win : Wins w A S False) (zf : ZF M)
    (hw : Omega w) (hd : DoubleRun w D)
    (tb : LotteryTable w c T) : Prices w c D T S ∨ FailedDual w c := by
  by_cases bad : FailedDual w c
  · exact .inr bad
  left
  intro n i s di ms
  obtain ⟨P,hP⟩ := zf.impossible w c D T S n s
  by_contra fail
  refine bad ⟨n,P,hd.1.1.domain di,fun U h => ((hP U).1 h).1,
    hP.noOffer zf hw hd tb win di ms,?_⟩
  rintro m ε mw ep pos ⟨ρ,r⟩
  exact fail ⟨ε,ρ,⟨m,mw,ep⟩,pos,hP.price r⟩

end IU844
