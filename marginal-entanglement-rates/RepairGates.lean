module

public import RepairCell
public import RepairPhysical

@[expose] public section

/-! Distributed implementation, at the level of individual gates.
No measurement or joint change of basis across the data block is applied.
A round uses the controlled one-site reflection, a local address reflection,
and a one-site reset on a single classically measured address. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Physical
variable {A H : Type} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]
abbrev Operator (A H : Type) := Matrix (A → H) (A → H) ℂ

def gate (i : A) (T : Matrix H H ℂ) : Operator A H :=
  Matrix.of fun y z => ∑ a, if Function.update y i a = z then T (y i) a else 0

lemma gate_mul (i : A) (T : Matrix H H ℂ) (X : Operator A H) (y x : A → H) :
    (gate i T * X) y x = atSite i T (fun z => X z x) y := by
  simp only [Matrix.mul_apply,gate,Matrix.of_apply,Finset.sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp [atSite]

variable [Zero H] {S : Finset A}
def oracle (W : A → Matrix H H ℂ) : Option S → Operator A H
  | none => 1
  | some i => gate i.val (test (W i.val))

def overwrite (W : A → Matrix H H ℂ) (h : H) : Option S → Operator A H
  | none => if h=0 then 1 else 0
  | some i => gate i.val (resetGate (W i.val) h)

lemma oracular {W : A → Matrix H H ℂ} (hW : ∀ i, (W i)ᴴ * W i = 1)
    (a : Option S) (y x : A → H) :
    (oracle W a * copies A W) y x =
       if read x a ≠ 0 then -copies A W y x else copies A W y x := by
  cases a with
  | none => simp [oracle,read]
  | some i => rw [oracle,gate_mul,full_phase hW];rfl

lemma discard {W : A → Matrix H H ℂ} (hW : ∀ i, (W i)ᴴ * W i = 1)
    (h : H) (a : Option S) (y x : A → H) :
    (overwrite W h a * copies A W) y x =
      if h = read x a then copies A W y (reset x a) else 0 := by
  cases a with
  | none => by_cases hh : h=0 <;> simp [overwrite,hh,read,reset]
  | some i => rw [overwrite,gate_mul,full_reset hW];rfl

/-- Conditional address amplitudes, operator-valued. One iterate first
sends the addressed register to the referee for the phase test, then
reflects just the address in its original state. -/
def live (W : A → Matrix H H ℂ) (u : Option S → ℝ) : ℕ → Option S → Operator A H
  | 0,a => (u a : ℂ) • (1 : Operator A H)
  | t+1,a =>
      ((2:ℂ) * u a) • (∑ b, (u b : ℂ) • (oracle W b * live W u t b)) -
        oracle W a * live W u t a

lemma scale_column {P Q : Operator A H} {x : A → H} {c : ℂ}
    (h : ∀ y, P y x = c * Q y x) (V : Operator A H) (y : A → H) :
    (V * P) y x = c * (V * Q) y x := by
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  exact sum_congr rfl fun z _ => by rw [h z,mul_left_comm]

lemma live_columns {W : A → Matrix H H ℂ} (hW : ∀ i, (W i)ᴴ * W i = 1)
    (u : Option S → ℝ) (x : A → H) (t : ℕ) (a : Option S) (y : A → H) :
    (live W u t a * copies A W) y x =
      (iterate u (fun b => read x b ≠ 0) t a : ℂ) * copies A W y x := by
  induction t generalizing a y with
  | zero => simp [live,iterate]
  | succ t ih =>
    have step (b : Option S) :
        (oracle W b * live W u t b * copies A W) y x =
          (phase (fun c => read x c ≠ 0) (iterate u (fun c => read x c ≠ 0) t) b : ℂ) *
          copies A W y x := by
      rw [Matrix.mul_assoc,scale_column (ih b),oracular hW]
      by_cases h : read x b = 0 <;> simp [phase,h]
    rw [live,Matrix.sub_mul,Matrix.smul_mul,Matrix.sum_mul]
    simp only [Matrix.smul_mul,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,step,iterate,reflect,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,
      Complex.ofReal_sum]
    simp only [← mul_assoc,← Finset.sum_mul]
    ring

def branch (S : Finset A) (W : A → Matrix H H ℂ) (a : Option S) (h : H) : Operator A H :=
  overwrite W h a * live W (address S (queries S.card)) (queries S.card) a

lemma compiled {W : A → Matrix H H ℂ} (hW : ∀ i, (W i)ᴴ * W i = 1)
    (a : Option S) (h : H) :
    branch S W a h = copies A W * (patch (H:=H) S).K (a,h) * (copies A W)ᴴ := by
  have ht : branch S W a h * copies A W = copies A W * (patch (H:=H) S).K (a,h) := by
    ext y x
    rw [branch,Matrix.mul_assoc,scale_column (live_columns hW _ x _ a),discard hW]
    rw [Matrix.mul_apply (M:=copies A W)]
    simp only [Program.K,Matrix.of_apply,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
    change (if h = read x a then (weight S x a : ℂ) * copies A W y (reset x a) else 0) =
      copies A W y (reset x a) * ((if h = read x a then weight S x a else 0:ℝ):ℂ)
    by_cases he : h = read x a <;> simp [he,mul_comm]
  rw [← ht,Matrix.mul_assoc,right_basis hW,mul_one]

#print axioms live_columns
#print axioms compiled
end Marginal.Physical
end
