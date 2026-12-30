import IU13BNativeRule5FactorElementary
import IU13BNativeRule5ScopeElementary
import IU13BNativeRule5QuotientIso
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 38000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- All source relation bounds for the actual rank come from the same
inaccessible δ. The internal naturals are fixed below τ. -/
theorem QuotientValues.bounded_elementary {δ H U τ α A E j P Z c X Y : V.obj}
    (qv : QuotientValues V U τ α A E j P Z c)
    (d : Inaccessible V δ) (h : levels V δ H)
    (k : Inaccessible V τ) (ar : V.mem A (V.app H δ))
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X)
    (fix : ∀ b, V.mem b τ → V.app j b = b)
    (allTuple : ∀ n s, V.mem n V.omega → V.Map s n Z → V.mem s Y)
    (wit : ∀ n s R a, V.mem n V.omega → V.Map s n Z → V.mem R X →
      (∀ x y, V.atPair R x y → V.mem y A) → V.mem a Y →
      V.atPair (V.app j R) s a → ∃ y, V.mem y Z ∧ V.atPair (V.app j R) s y) :
    ∃ J, Elementary V A Z J ∧ ∀ a, V.mem a A → V.app J a = V.app j a := by
  have nat := h.trans d.1.1 (at_top _ _) _ (rank_omega_mem d h)
  refine Factor.actual_factor_elementary e tx ty (inc _ ar) qv.range
    (fun _ ax => qv.constant_mem ax) (fun _ nw => inc _ (nat _ nw))
    (fun _ nw => fix _ (k.1.1.1 _ k.2.1 _ nw)) ?_ ?_ allTuple wit
  · intro n C nw codes
    exact inc _ (rank_power_mem d h (Scope.codes_rank d h (nat _ nw) ar codes))
  · intro n C D i R nw codes rel
    obtain ⟨S,s⟩ := V.cartesian C A
    have sr := limit_rank_product_object d h (Scope.codes_rank d h (nat _ nw) ar codes) ar s
    exact inc _ (rank_subset_mem h sr (fun _ r => (s _).mpr (rel.1 _ r)))

end IU13B1.RankClock.Rule5
