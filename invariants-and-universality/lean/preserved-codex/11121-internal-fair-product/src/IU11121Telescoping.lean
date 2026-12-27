import IU11121Slack
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F K M L : N V} {l h o z : V.obj}

def Budget (m l k x y : N V) := x*(m*(k+1)) ≤ (y+debit V*k)*(m*(k+1)) + (1+1)*l*k

theorem budget_step {U W Z : N V} (hm : 0 < M)
    (est : Budget M L K A B) (un : U+B ≤ A+W+allowance V)
    (cost : W*precision M K ≤ (Z+1)*precision M K + (1+1)*L) :
    Budget M L (K+1) U Z := by
  let d := precision M K
  have hp := (prec_pos hm K).le
  have h1 := mul_le_mul_of_nonneg_right un hp
  have h2 := mul_le_mul_of_nonneg_right (show A*(M*(K+1)) ≤ _ from est) (next_pos (K+1)).le
  have h3 := add_le_add (add_le_add h1 h2) cost
  have t : U*(M*(K+1+1))*(K+1) + ((B+A+W)*d) ≤
      ((Z+debit V*(K+1))*(M*(K+1+1))+(1+1)*L*(K+1))*(K+1) + ((B+A+W)*d) := by
    calc
      _ = (U+B)*d+A*(M*(K+1))*(K+1+1)+W*d := by unfold d precision; ring
      _ ≤ (A+W+allowance V)*d +
          ((B+debit V*K)*(M*(K+1))+(1+1)*L*K)*(K+1+1) + ((Z+1)*d+(1+1)*L) := h3
      _ = _ := by unfold d precision debit; ring
  unfold Budget
  exact le_of_not_gt fun bad => (add_lt_add_left (times_lt bad (next_pos K)) _).not_ge t

theorem budget_first (hm : 0 < M) (h : A*precision M 0 ≤ (B+1)*precision M 0 + (1+1)*L) :
    Budget M L (0+1) A B := by
  apply budget_step (K := 0) (A := 0) (B := 0) (W := A) hm _ _ h
  · simp [Budget]
  · simpa using (le_add_of_nonneg_right (N.nonneg (allowance V)) : A ≤ A+allowance V)

theorem budget_total (est : Budget M L K A B) :
    A*M ≤ (B+debit V*K)*M+(1+1)*L := by
  have h : A*M*(K+1) ≤ ((B+debit V*K)*M+(1+1)*L)*(K+1) := by
    calc
      _ = A*(M*(K+1)) := by ring
      _ ≤ (B+debit V*K)*(M*(K+1))+(1+1)*L*K := est
      _ ≤ (B+debit V*K)*(M*(K+1))+(1+1)*L*(K+1) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (plus_incr _ N.one_pos).le (N.nonneg _)) _
      _ = _ := by ring
  exact le_of_not_gt fun bad => (times_lt bad (next_pos K)).not_ge h

theorem budget_round (cx : Cut V.toSets x) (cy : Cut V.toSets y) (hm : 0 < M)
    (all : ∀ l, 0 < l → Budget M l K (idx V x l) (idx V y l)) :
    idx V x M ≤ idx V y M + (1+(1+1)+1) := by
  let j := debit V*K+1
  have hj : 0 < j := next_pos _
  have l := (rescale cx hm hj).1
  have r := (rescale cy hm hj).2
  have s := budget_total (all _ (times_pos hm hj))
  have aux : idx V x (M*j) ≤ idx V y (M*j)+debit V*K+(1+1)*j := by
    apply le_of_not_gt
    intro bad
    have t := times_lt bad hm
    rw [add_mul,mul_right_comm (1+1) j M] at t
    rw [mul_assoc (1+1) M j] at t
    exact t.not_ge s
  have v : idx V x M*j ≤ (idx V y M + (1+(1+1)+1))*j := by
    apply l.trans
    calc
      _ ≤ (idx V y M+1)*j+debit V*K+(1+1)*j+1 := add_le_add_left
        (aux.trans (add_le_add_left (add_le_add_left r _) _)) _
      _ = _ := by unfold j; ring
  exact le_of_not_gt fun bad => (times_lt bad hj).not_ge v

end
end IU11121.ProductSpace

