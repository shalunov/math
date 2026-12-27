import IU11122IntervalOpenCodes

set_option maxHeartbeats 9000000
set_option maxRecDepth 3600
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j x b μ d S c F ν p q r s t i e : V.obj}
variable {A B U K H E G T : V.obj} {a h D : N V}

variable (P : BinaryPushforward V j x b μ d S c F ν) (book : OpenBook V S c K H)
include P book

/-- A single open interval below a given strict price threshold.
The larger half-open interval is still contained in the unit segment. -/
theorem interior_open_bound (pD : 0 < D) (top : a+h < D)
    (ha : ∀ y, V.mem y A ↔ V.mem y S ∧ V.mem (plusQ a D) y ∧ ¬ V.mem (plusQ (a+h) D) y)
    (pr : PosRat V.toSets r) (above : RatLT V.toSets (frac h D) r) :
    ∃ i, V.mem i K ∧ V.sub A (V.app H i) ∧ ¬ V.mem r (V.app ν (V.app H i)) := by
  obtain ⟨L,W,M,pM,cap,left,wider,small⟩ := interval_slack pD top pr above
  obtain ⟨i,mi,sub,dec⟩ := interval_open_code book pD ha pM wider
  obtain ⟨B,_,mb,hb,_,_,_,mass,_⟩ := rational_interval_pullback P L W M pM cap
  have inc := open_in_wider_interval P pD pM left dec hb
  refine ⟨i,mi,sub,fun mr => ?_⟩
  have rev := ((mass r).mp (measure_mono P.prob (book.2.1.2 _ mi).1 mb inc _ mr)).2
  obtain ⟨u,v,_,pv,rfl⟩ := read_pos pr
  exact ((frac_lt pM pv).mp small).not_gt ((frac_lt (A := u) (C := W) pv pM).mp rev)

/-- At the top boundary, the open code with right endpoint 2 has
the very same preimage on x as the original interval ending at 1.
Its charge follows from the two pushforward identities. -/
theorem top_open_charge (pD : 0 < D) (top : a+h = D) (ma : V.mem A c)
    (ha : ∀ y, V.mem y A ↔ V.mem y S ∧ V.mem (plusQ a D) y ∧ ¬ V.mem (plusQ (a+h) D) y) :
    ∃ i t, V.mem i K ∧ V.sub A (V.app H i) ∧ V.mem t b ∧
      Pre V.toSets x F A t ∧ Pre V.toSets x F (V.app H i) t ∧
      V.app ν (V.app H i) = V.app ν A := by
  have wider : (a+h)*1 < (1+1)*D := by
    rw [top,mul_one,add_mul,one_mul]
    exact plus_incr D pD
  obtain ⟨i,mi,sub,dec⟩ := interval_open_code book pD ha N.one_pos wider
  obtain ⟨t,mt,pre⟩ := P.measurable.2 _ ma
  have same : Pre V.toSets x F (V.app H i) t := by
    intro u
    rw [pre u]
    refine and_congr_right fun mu => ⟨sub _,fun m => ?_⟩
    obtain ⟨sy,lo,_⟩ := (dec _).mp m
    refine (ha _).mpr ⟨sy,lo,fun bad => ?_⟩
    have lt := (lessQ_pp pD N.one_pos).mp ((P.unit u mu).2 _ bad)
    rw [top,mul_one,one_mul] at lt
    exact lt_irrefl _ lt
  exact ⟨i,t,mi,sub,mt,pre,same,(P.push _ _ (book.2.1.2 _ mi).1 mt same).trans
    (P.push _ _ ma mt pre).symm⟩

/-- One actual entry of the book rules out the common strict witness
of any price test starting outside the interval mass. -/
theorem interval_price_test (pD : 0 < D) (top : a+h ≤ D) (ma : V.mem A c)
    (ha : ∀ y, V.mem y A ↔ V.mem y S ∧ V.mem (plusQ a D) y ∧ ¬ V.mem (plusQ (a+h) D) y)
    (mass : Weight h D (V.app ν A)) (test : PriceTest V K H c ν A q) :
    V.mem q (V.app ν A) := by
  obtain ⟨pq,r,pr,qr,all⟩ := test
  rcases top.eq_or_lt with eq|lt
  · obtain ⟨i,_,mi,sub,_,_,_,charge⟩ := top_open_charge P book pD eq ma ha
    have mr := single_open_test P.prob book mi sub all
    rw [charge] at mr
    exact (P.prob.2.2.1 _ ma).2.2 _ _ pq mr qr
  by_contra miss
  have above := above_interval_weight pD mass pq pr qr miss
  obtain ⟨i,mi,sub,no⟩ := interior_open_bound P book pD lt ha pr above
  exact no (single_open_test P.prob book mi sub all)

end
end IU11122
