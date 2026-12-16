module

public import RepairCollisions
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section


/-! Dyadic padding and a deterministic worst-case communication budget. -/
open Finset Filter
open scoped Topology
noncomputable section
namespace Marginal
def level (s : ℕ) := Nat.clog 4 s
def queries (s : ℕ) := 2 ^ level s
def cost (s : ℕ) := (level s + 1) * queries s
def width (m k : ℕ) := m / (4^k) + 1

lemma dyadic (k : ℕ) : (2:ℕ)^k * 2^k = 4^k := by
  rw [← mul_pow];rfl

lemma block_size (s : ℕ) : s ≤ (queries s)^2 := by
  rw [queries,sq,dyadic]
  exact Nat.le_pow_clog (by decide) _

lemma address_space (s : ℕ) : s+1 ≤ 2^(2*level s+1) := by
  rw [pow_succ, pow_mul]
  have := Nat.le_pow_clog (show 1 < 4 by decide) s
  have h : 0 < 4 ^ level s := by positivity
  change s+1 ≤ 4^level s*2
  unfold level at *
  omega

lemma level_gap (k t : ℕ) : k+t+1+1 ≤ 2*(k+1)*2^t := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ,← mul_assoc];omega

lemma cost_at (k s : ℕ) :
    cost s * 2^k ≤ 4*(k+1)*(4^k+s) := by
  unfold cost queries
  by_cases h : level s ≤ k
  · calc
      _ ≤ (k+1) * 2^k * 2^k := by gcongr <;> norm_num
      _ = (k+1) * 4^k := by rw [mul_assoc,dyadic]
      _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
  · obtain ⟨t,ht⟩ : ∃ t,level s=k+t+1 := ⟨level s - (k+1),by omega⟩
    have hq : k+t < level s := by omega
    have hs := Nat.pow_lt_of_lt_clog (b:=4) (x:=s) hq
    rw [ht]
    calc
      _ ≤ 2*(k+1)*2^t * 2^(k+t+1) * 2^k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (level_gap k t))
      _ = 4*(k+1)*4^(k+t) := by
        rw [← dyadic (k+t),pow_succ,pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hs.le.trans (Nat.le_add_left _ _))

lemma width_pos (m k : ℕ) : 0 < width m k := Nat.succ_pos _

lemma width_ge (m k : ℕ) : m ≤ 4^k * width m k := by
  have h := Nat.mod_add_div m (4^k)
  have r := Nat.mod_lt m (by positivity : 0 < 4^k)
  rw [width,mul_add,mul_one];omega

lemma width_le (m k : ℕ) (h : 4^k ≤ m) :
    width m k * 4^k ≤ 2*m := by
  rw [width,add_mul,one_mul];have := Nat.div_mul_le_self m (4^k)
  omega

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
def cell (f : A → B) (b : B) : Finset A := univ.filter fun i => f i = b

def roundCost (f : A → B) : ℕ := ∑ b, cost (cell f b).card

lemma sum_cell (f : A → B) : ∑ b, (cell f b).card = Fintype.card A := by
  simp only [cell,card_filter]
  rw [sum_comm]
  simp

lemma round_bound (k : ℕ) (h : 4^k ≤ Fintype.card A)
    (f : A → Fin (width (Fintype.card A) k)) :
    roundCost f * 2^k ≤ 12 * (k+1) * Fintype.card A := by
  rw [roundCost,sum_mul]
  calc
    _ ≤ ∑ b, 4*(k+1)*(4^k+(cell f b).card) := sum_le_sum fun _ _ => cost_at _ _
    _ = 4*(k+1)*(width (Fintype.card A) k * 4^k + Fintype.card A) := by
      rw [← mul_sum,sum_add_distrib,sum_const,sum_cell,card_univ,Fintype.card_fin,
        smul_eq_mul]
    _ ≤ _ := by
      have hh := width_le (Fintype.card A) k h
      nlinarith

lemma schedule_step {m k a b : ℕ}
    (ha : a*2^k ≤ 12*(k+1)*m) (hb : b*2^(k+1) ≤ 24*(k+1+2)*m) :
    (a+b)*2^k ≤ 24*(k+2)*m := by
  rw [pow_succ] at hb
  nlinarith

lemma relative_cost_zero :
    Tendsto (fun k : ℕ => 24 * ((k:ℝ)+2) / 2^k) atTop (𝓝 0) := by
  have a := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2))
  have b := (tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ)<2))
  have c := (a.add (b.const_mul 2)).const_mul 24
  convert c using 1
  · ext k
    simp only [pow_one,pow_zero]
    ring
  · ring_nf

#print axioms cost_at
#print axioms round_bound
end Marginal
end
