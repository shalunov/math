import CoinLift

/-! O is the open complement of a closed set of positive outer measure.
The lower bound is one internal exponent, with no measure values. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 3000000

def CoinPositive (O : V) :=
  M.Sub O h.tape ∧
  (∀ t, M.E t O → ∃ n c, M.E n M.N ∧ M.IsFun c n M.two ∧ M.Sub c t ∧
    ∀ u, M.E u h.tape → M.Sub c u → M.E u O) ∧
  ∃ k, M.E k M.N ∧ ∀ P, h.PrefixCap k h.tape P →
    ∃ t, M.E t h.tape ∧ ¬ M.E t O ∧ ¬ M.E t P

end IU872.ZF.Ops.Model

