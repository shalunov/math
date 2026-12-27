import IU11122BinaryPushforward

set_option maxHeartbeats 6500000
set_option maxRecDepth 3000
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j x b μ d S c F ν e t : V.obj}
variable {A B C D : N V}
variable (P : BinaryPushforward V j x b μ d S c F ν)
include P

/-- An interior dyadic on the actual doubling graph. Both fractions are
compared by cross multiplication, including a lower bound of zero. -/
theorem rational_interpolate (pB : 0 < B) (pD : 0 < D)
    (lt : A*D < C*B) (top : C ≤ D) :
    ∃ n i : N V, i < P.eval.dy.width n ∧
      A * P.eval.dy.width n < i*B ∧ i*D < C * P.eval.dy.width n := by
  let n := 2*(B*D)
  let M := P.eval.dy.width n
  have pM : 0 < M := P.eval.dy.pos n
  have wide : 2*(B*D) < M := P.eval.dy.growth n
  obtain ⟨z,wz⟩ := low_set A B
  have cz := weight_cut pB wz
  let k := idx V z M
  have lo : k*B ≤ A*M := by
    rcases below_grid cz pM with eq|mem
    · change k = 0 at eq
      rw [eq,zero_mul]
      exact N.nonneg _
    exact ((frac_lt (A := k) (C := A) pM pB).mp ((wz _).mp mem).2).le
  have hi : A*M ≤ (k+1)*B := by
    exact le_of_not_gt fun h => over_grid cz pM
      ((wz _).mpr ⟨positive (next_pos k) pM,(frac_lt (A := k+1) (C := A) pM pB).mpr h⟩)
  have left : A*M < (k+1+1)*B :=
    hi.trans_lt (times_lt (plus_incr _ N.one_pos) pB)
  have right : (k+1+1)*D < C*M := by
    apply (times_iff pB).mp
    calc
      _ = k*B*D + 2*(B*D) := by ring
      _ ≤ A*M*D + 2*(B*D) := add_le_add_left (mul_le_mul_of_nonneg_right lo pD.le) _
      _ < A*M*D + M := plus_strict wide _
      _ = (A*D+1)*M := by ring
      _ ≤ C*B*M := mul_le_mul_of_nonneg_right (step_le.mpr lt) pM.le
      _ = _ := by ring
  have bound := right.trans_le (mul_le_mul_of_nonneg_right top pM.le)
  rw [mul_comm D M] at bound
  exact ⟨n,_,(times_iff pD).mp bound,left,right⟩

/-- The signed lower-ray events are monotone even for distinct
representatives of an equal rational. -/
theorem rational_lower_sub (pB : 0 < B) (pD : 0 < D)
    (le : A*D ≤ C*B) (he : ClosedLower V S A.val B.val e)
    (ht : ClosedLower V S C.val D.val t) : V.sub e t := by
  intro y my
  obtain ⟨sy,no⟩ := (closed_lower_iff.mp he y).mp my
  have cut := (P.eval.signed y).mp sy
  refine (closed_lower_iff.mp ht y).mpr ⟨sy,fun m => no ?_⟩
  rcases le.eq_or_lt with eq|lt
  · exact (duplicate_plus cut pB pD eq).mpr m
  exact cut.2.2.2 _ _ (sign_plus _ pB) m ((lt_pp pB pD).mpr lt)

end
end IU11122
