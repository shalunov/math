module
public import ChartCut
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP

variable {n p b : ℕ}

abbrev RowsOf (p n : ℕ) := Fin (p+1) → Fin n
abbrev Box (p b : ℕ) := Fin (p+1) → Fin b

def weight (a : Box p b) := ∑ i, (a i).val
def monomial (s : RowsOf p n) (x : Space n) (a : Box p b) :=
  ∏ i, x (s i) ^ (a i).val
def scaled (s : RowsOf p n) (h : ℝ) (x : Space n) (a : Box p b) :=
  monomial s (fun i => x i / h) a

theorem weight_le (a : Box p b) : weight a ≤ (p+1)*b := by
  simpa [weight] using Finset.sum_le_card_nsmul Finset.univ (fun i => (a i).val) b
    (fun i _ => (a i).isLt.le)

theorem scaled_eq (s : RowsOf p n) (h : ℝ) (x : Space n) (a : Box p b) :
    scaled s h x a = monomial s x a / h ^ weight a := by
  simp only [scaled,monomial,weight,div_pow,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]

theorem scaled_integral (s : RowsOf p n) {h : ℕ} (hh : 0 < h) (z : Fin n → ℤ) :
    integral (h^((p+1)*b)) (scaled (b := b) s ↑h (fun i => (z i:ℝ))) := by
  intro a
  refine ⟨(h:ℤ)^((p+1)*b-weight a) * ∏ i, z (s i) ^ (a i).val,?_⟩
  rw [scaled_eq]
  push_cast
  have he : (h:ℝ)^((p+1)*b) = (h:ℝ)^((p+1)*b-weight a) * h^weight a := by
    rw [← pow_add,Nat.sub_add_cancel (weight_le a)]
  rw [he,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ (by positivity : (h:ℝ) ≠ 0))]
  rfl

def zeroSet (s : RowsOf p n) (c : Box p b → ℝ) : Set (Space n) :=
  {x | (∑ a, c a * monomial s x a) = 0}

theorem descaled (s : RowsOf p n) {h : ℝ} (hh : 0 < h)
    {c : Box p b → ℤ} (hc : c ≠ 0) :
    ∃ d : Box p b → ℝ, d ≠ 0 ∧ ∀ x : Space n,
      (∑ a, (c a:ℝ) * scaled s h x a) = 0 → x ∈ zeroSet s d := by
  let d := fun a => (c a:ℝ) / h^weight a
  refine ⟨d,?_,fun x hx => ?_⟩
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
    exact Function.ne_iff.mpr ⟨i,div_ne_zero (Int.cast_ne_zero.mpr hi) (by positivity)⟩
  · apply Eq.trans _ hx
    apply Finset.sum_congr rfl
    intro a _
    rw [scaled_eq]
    unfold d
    ring

/-- Exponents are chosen before any parameter value or sample point. -/
def mult (p w : ℕ) := 2 * (1 + w * (p+1))
def side (p w : ℕ) := 3 * mult p w ^ p + 1
def order (p w : ℕ) := (1 + w*((p+1)*side p w))*2

theorem mass (p w : ℕ) : 3 * order p w ^ p < Fintype.card (Box p (side p w)) := by
  have h : order p w ≤ mult p w * side p w := by
    unfold order mult
    have : 0 < side p w := Nat.succ_pos _
    nlinarith
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h p))
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,pow_succ,mul_pow,← mul_assoc,
    mul_comm (side p w ^ p)]
  exact Nat.mul_lt_mul_of_pos_right (show 3*mult p w^p < side p w by unfold side; omega)
    (pow_pos (show 0 < side p w by unfold side; omega) _)

theorem exponent (p w N : ℕ) :
    (N * (N^w)^((p+1)*side p w))^2 = N^(order p w) := by
  rw [← pow_mul,← pow_succ',← pow_mul,order,add_comm (w * _)]

end EAC.ResultI.Count.HP
end
