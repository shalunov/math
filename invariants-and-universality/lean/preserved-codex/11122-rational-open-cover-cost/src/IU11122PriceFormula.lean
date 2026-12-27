import IU11122ChargeGuards

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j x b μ d S c F ν e t y u v w z p q r s l i n : V.obj}
variable {A B C U K L R H Q E G T X : V.obj}

/-- All code lists, event lists, totals and finite indices here range
over objects of V. The larger test r is shared by all covers. -/
def PriceTest (V : ZFCModel.{0}) (K H c ν A q : V.obj) :=
  PosRat V.toSets q ∧ ∃ r, PosRat V.toSets r ∧ RatLT V.toSets q r ∧
    ∀ p E s, OpenCover V K H c A p E → Totals V ν E s →
      ∃ n, V.mem n V.omega ∧ V.mem r (V.app s n)

def RawPriceTest (V : ZFCModel.{0}) (K H c ν A q : V.obj) :=
  PosRat V.toSets q ∧ ∃ r, PosRat V.toSets r ∧ RatLT V.toSets q r ∧
    ∀ p E s, RawOpenCover V K H c A p E → RawCharges V ν E s →
      ∃ n t, V.mem n V.omega ∧ V.atPair s n t ∧ V.mem r t

theorem dRawPriceTest (V : ZFCModel.{0}) (K H c ν A q : Nat) :
    V.D (fun z => RawPriceTest V (z K) (z H) (z c) (z ν) (z A) (z q)) := by
  unfold RawPriceTest
  repeat' first | apply dRat | apply dLt | apply dRawOpenCover | apply dRawCharges |
    apply D.atPair | apply D.atom | apply D.some | apply D.every | apply D.imp |
    apply D.both | apply liftatom | apply tIndex | apply tOmega

def OpenPrice (V : ZFCModel.{0}) (K H c ν A t : V.obj) :=
  ∀ q, V.mem q t ↔ PriceTest V K H c ν A q

def RawOpenPrice (V : ZFCModel.{0}) (K H c ν A t : V.obj) :=
  ∀ q, V.mem q t ↔ RawPriceTest V K H c ν A q

theorem dRawOpenPrice (V : ZFCModel.{0}) (K H c ν A t : Nat) :
    V.D (fun z => RawOpenPrice V (z K) (z H) (z c) (z ν) (z A) (z t)) := by
  unfold RawOpenPrice
  repeat' first | apply dRawPriceTest | apply D.atom | apply D.every | apply D.iff

theorem price_unique (a : OpenPrice V K H c ν A u) (b' : OpenPrice V K H c ν A v) :
    u = v := V.laws.ext _ _ fun q => (a q).trans (b' q).symm

variable (pr : Probability V.toSets S c ν) (book : OpenBook V S c K H)
include pr book

theorem rawPriceTest_iff :
    RawPriceTest V K H c ν A q ↔ PriceTest V K H c ν A q := by
  refine and_congr_right fun _ => exists_congr fun r =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h p E s cov tot
    obtain ⟨n,v,mn,sv,mv⟩ := h p E s ((rawOpenCover_iff book).mpr cov)
      ((rawCharges_iff pr cov.1.2.1).mpr tot)
    obtain ⟨_,ms⟩ := tot.1
    exact ⟨n,mn,by rw [map_at ms sv]; exact mv⟩
  intro h p E s raw charges
  have cov := (rawOpenCover_iff book).mp raw
  have tot := (rawCharges_iff pr cov.1.2.1).mp charges
  obtain ⟨n,mn,hv⟩ := h p E s cov tot
  obtain ⟨_,ms⟩ := tot.1
  exact ⟨n,_,mn,(ms.2 _ mn).2,hv⟩

theorem rawOpenPrice_iff :
    RawOpenPrice V K H c ν A t ↔ OpenPrice V K H c ν A t :=
  forall_congr' fun _ => iff_congr Iff.rfl (rawPriceTest_iff pr book)

/-- Separation takes place on the literal positive-ratio pool. -/
theorem open_price_set (A : V.obj) : ∃! t, OpenPrice V K H c ν A t := by
  obtain ⟨Q,_,hq,_,_⟩ := ratio_codes V
  obtain ⟨t,ht⟩ := V.cut Q (push K (push H (push c (push ν (V.env A)))))
    (fun z => RawPriceTest V (z 1) (z 2) (z 3) (z 4) (z 5) (z 0))
    (dRawPriceTest V 1 2 3 4 5 0)
  have exactTest : OpenPrice V K H c ν A t := by
    intro q
    exact (ht q).trans ((and_iff_right_of_imp
      (fun h => (hq q).mpr h.1)).trans (rawPriceTest_iff pr book))
  exact ⟨t,exactTest,fun _ h => price_unique h exactTest⟩

/-- Every code list has a unique pair of actual event and cost sequences. -/
theorem list_charges (mp : V.Map p V.omega K) :
    ∃ E s, EventList V K H c p E ∧ Totals V ν E s ∧
      (∀ n, V.mem n V.omega → OpenDecode V S (V.app p n) (V.app E n)) ∧
      ∀ G t, EventList V K H c p G → Totals V ν G t → G = E ∧ t = s := by
  obtain ⟨E,ls,dec⟩ := make_event_list book mp
  obtain ⟨s,tot⟩ := probability_totals pr ls.2.1
  refine ⟨E,s,ls,tot,dec,?_⟩
  intro G t lg tg
  have eq := V.map_ext lg.2.1 ls.2.1 fun n mn =>
    (lg.2.2 n mn).trans (ls.2.2 n mn).symm
  subst G
  exact ⟨rfl,probability_totals_unique pr ls.2.1 tg tot⟩

end
end IU11122
