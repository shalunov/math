module
public import SKBathTransfer

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S : Finset (Bond n)} {i e : Bond n} {f : Twins n → ℝ} {L : ℝ}

def jumpL (e : Bond n) (x : Twins n) := x.1 e - x.2 e

def linearize (f : Twins n → ℝ) (L : ℝ) (e : Bond n) (x : Twins n) :=
  (f x + f (exchange {e} x))/2 + L * jumpL e x

theorem jump_move (e i : Bond n) (x : Twins n) :
    jumpL i (exchange {e} x) = if i=e then -jumpL i x else jumpL i x := by
  by_cases a : i = e <;> simp [jumpL,exchange,switchAt,a]

theorem exchange_twice (e : Bond n) (x : Twins n) : exchange {e} (exchange {e} x) = x := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    by_cases a : i=e <;> simp [exchange,switchAt,a]

theorem exchange_commute (e i : Bond n) (x : Twins n) :
    exchange {e} (exchange {i} x) = exchange {i} (exchange {e} x) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    by_cases a : j=e <;> by_cases b : j=i <;> simp [exchange,switchAt,a,b]

theorem linearize_change (hi : i ≠ e) (x : Twins n) :
    linearize f L e x - linearize f L e (exchange {i} x) =
    ((f x-f (exchange {i} x)) + (f (exchange {e} x) - f (exchange {i} (exchange {e} x))))/2 := by
  rw [linearize,linearize,jump_move,if_neg (Ne.symm hi),exchange_commute e i]
  ring

theorem linearize_self (f : Twins n → ℝ) (L : ℝ) (e : Bond n) (x : Twins n) :
    linearize f L e x - linearize f L e (exchange {e} x) = 2*L*jumpL e x := by
  rw [linearize,linearize,jump_move,if_pos rfl,exchange_twice]
  ring

structure TwistControl (L : ℝ) (S : Finset (Bond n)) (f : Twins n → ℝ) : Prop where
  meas : Measurable f
  odd : ∀ x : Twins n, f x.swap = -f x
  exactEdge : ∀ i ∉ S, ∀ x, f x - f (exchange {i} x) = 2*L*jumpL i x
  edge : ∀ i ∈ S, ∀ x, |f x - f (exchange {i} x)| ≤ 2*L*|jumpL i x|

theorem linearize_next (he : e ∉ S) (h : TwistControl L (insert e S) f) :
    TwistControl L S (linearize f L e) := by
  constructor
  · exact ((h.meas.add (h.meas.comp (exchange_preserves {e}).measurable)).div_const _).add
      (measurable_const.mul (((measurable_pi_apply e).comp measurable_fst).sub
        ((measurable_pi_apply e).comp measurable_snd)))
  · intro x
    unfold linearize
    rw [h.odd,show exchange {e} x.swap = (exchange {e} x).swap from rfl,h.odd]
    unfold jumpL
    simp only [Prod.fst_swap,Prod.snd_swap]
    ring
  · intro i a x
    by_cases k : i=e
    · subst i;exact linearize_self ..
    have l := h.exactEdge i (by simp [k,a])
    rw [linearize_change k,l,l,jump_move,if_neg k]
    ring
  · intro i a x
    have k : i ≠ e := by rintro rfl;contradiction
    have l := h.edge i (Finset.mem_insert_of_mem a)
    rw [linearize_change k,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have u := l (exchange {e} x)
    rw [jump_move,if_neg k] at u
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr ((abs_add_le ..).trans (by linarith [l x]))

-- REPORTS
end SK
end
end
#check SK.jump_move
#print axioms SK.jump_move
#check SK.exchange_twice
#print axioms SK.exchange_twice
#check SK.exchange_commute
#print axioms SK.exchange_commute
#check SK.linearize_change
#print axioms SK.linearize_change
#check SK.linearize_self
#print axioms SK.linearize_self
#check SK.linearize_next
#print axioms SK.linearize_next
