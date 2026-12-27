import IU11122IntervalOpenBounds

set_option maxHeartbeats 9000000
set_option maxRecDepth 3600
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j x b μ d S c F ν p q r s t i e : V.obj}
variable {A B U K H E G T : V.obj} {a h D : N V}

variable (P : BinaryPushforward V j x b μ d S c F ν)
variable (prices : RationalOpenPrices V x b μ S c F ν U K H T G)
include P prices

/-- The price is at most the probability for every event with the
literal signed-cut membership test. Its measurability and membership
in the domain of G follow from that test. -/
theorem open_cover_cost_le_rational_interval (a h D : N V) (pD : 0 < D) (top : a+h ≤ D)
    (ha : ∀ y, V.mem y A ↔ V.mem y S ∧ V.mem (plusQ a D) y ∧ ¬ V.mem (plusQ (a+h) D) y) :
    V.sub (V.app G A) (V.app ν A) := by
  obtain ⟨e,_,me,he,_,_,_,wt,_⟩ := rational_interval_pullback P a h D pD top
  have eq : e = A := V.laws.ext _ _ fun y => (he y).trans (ha y).symm
  subst e
  have sub := interval_in_unit_segment P prices.segment pD top ha
  have cost := (prices.price A sub).2.2.2
  exact fun q mq => interval_price_test P prices.book pD top me ha wt ((cost q).mp mq)

/-- Exact agreement, including every internal denominator and both
boundary cases. The event has the unchanged binary pullback. -/
theorem rational_interval_price (a h D : N V) (pD : 0 < D) (top : a+h ≤ D) :
    ∃ A t, V.mem A c ∧ V.sub A U ∧
      (∀ y, V.mem y A ↔ V.mem y S ∧ V.mem (plusQ a D) y ∧ ¬ V.mem (plusQ (a+h) D) y) ∧
      V.mem t b ∧ Pre V.toSets x F A t ∧ V.app ν A = V.app μ t ∧
      V.app G A = V.app ν A ∧ Weight h D (V.app G A) ∧
      (A = V.empty ↔ h = 0) ∧ (t = V.empty ↔ h = 0) ∧
      (∀ y, ZeroCut V y → ¬ V.mem y A) ∧
      (∀ y, V.mem y S → Principal V (plusQ 1 1) y →
        (V.mem y A ↔ a < D ∧ a+h = D)) := by
  obtain ⟨A,t,ma,ha,mt,pre,push,wt,_,rest⟩ := rational_interval_pullback P a h D pD top
  have sub := interval_in_unit_segment P prices.segment pD top ha
  have upper := open_cover_cost_le_rational_interval P prices a h D pD top ha
  have lower := probability_le_open_cover_cost P prices ma sub
  have eq : V.app G A = V.app ν A := V.laws.ext _ _ fun q => ⟨upper q,lower q⟩
  exact ⟨A,t,ma,sub,ha,mt,pre,push,eq,by rw [eq]; exact wt,rest⟩

end
end IU11122
