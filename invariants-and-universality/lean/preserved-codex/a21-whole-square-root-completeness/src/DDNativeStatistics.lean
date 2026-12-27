import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Ring

open scoped BigOperators Classical
namespace ToralAbC.Nested.Descent.Shift.Paired.Native

noncomputable def mean {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x, f x

noncomputable def bell {X : Type} (x y : X) : ℝ := if x = y then 1 else 0

theorem mean_smul {X : Type} [Fintype X] (r : ℝ) (f : X → ℝ) :
    mean (fun i => r * f i) = r * mean f := by
  simp only [mean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem mean_sum {X A : Type} [Fintype X] [Fintype A] (f : X → A → ℝ) :
    mean (fun i => ∑ a, f i a) = ∑ a, mean (fun i => f i a) := by
  unfold mean
  rw [Finset.sum_comm, Finset.mul_sum]

theorem mean_product {X Y : Type} [Fintype X] [Fintype Y] (f : X → ℝ) (g : Y → ℝ) :
    mean (fun x : X × Y => f x.1 * g x.2) = mean f * mean g := by
  unfold mean
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, Fintype.card_prod, Nat.cast_mul, mul_inv_rev]
  ring

theorem mean_push {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W]
    (p : X → W) (q : Y → W)
    (h : ∀ z, mean (fun x => bell (p x) z) = mean (fun y => bell (q y) z))
    (f : W → ℝ) :
    mean (fun x => f (p x)) = mean (fun y => f (q y)) := by
  have he (a : W) : (∑ z : W, f z * bell a z) = f a := by
    simp only [bell, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ a f]
    simp
  calc
    _ = mean (fun x => ∑ z : W, f z * bell (p x) z) :=
      congrArg mean (funext (fun x => (he (p x)).symm))
    _ = ∑ z : W, f z * mean (fun x => bell (p x) z) := by
      rw [mean_sum]
      apply Finset.sum_congr rfl
      intro z _
      exact mean_smul _ _
    _ = ∑ z : W, f z * mean (fun y => bell (q y) z) := by simp only [h]
    _ = mean (fun y => ∑ z : W, f z * bell (q y) z) := by
      rw [mean_sum]
      apply Finset.sum_congr rfl
      intro z _
      exact (mean_smul _ _).symm
    _ = _ := congrArg mean (funext (fun y => he (q y)))

theorem bell_pair {A B : Type} (p q : A × B) :
    bell p q = bell p.1 q.1 * bell p.2 q.2 := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  by_cases ha : a=c <;> by_cases hb : b=d <;> simp [bell,ha,hb]

theorem mean_joint_push {X A B : Type} [Fintype X] [Fintype A] [Fintype B]
    (p : X → A) (q : X → B)
    (h : ∀ (f : A → ℝ) (g : B → ℝ),
      mean (fun x => f (p x) * g (q x)) = mean f * mean g)
    (F : A × B → ℝ) :
    mean (fun x => F (p x, q x)) = mean F := by
  apply mean_push (fun x => (p x, q x)) id _ F
  intro z
  simp only [bell_pair, id_eq]
  exact (h (fun a => bell a z.1) (fun b => bell b z.2)).trans
    (mean_product (fun a => bell a z.1) (fun b => bell b z.2)).symm

theorem mean_two_draws {X Y A B : Type} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (p : X → A) (q : Y → B)
    (hp : ∀ f : A → ℝ, mean (fun x => f (p x)) = mean f)
    (hq : ∀ g : B → ℝ, mean (fun y => g (q y)) = mean g)
    (F : A × B → ℝ) :
    mean (fun x : X × Y => F (p x.1, q x.2)) = mean F := by
  apply mean_joint_push (fun x : X × Y => p x.1) (fun x : X × Y => q x.2)
  intro f g
  exact (mean_product (fun x => f (p x)) (fun y => g (q y))).trans
    (congrArg₂ (· * ·) (hp f) (hq g))

theorem mean_sub {X : Type} [Fintype X] (f g : X → ℝ) :
    mean (fun i => f i - g i) = mean f - mean g := by
  unfold mean
  rw [Finset.sum_sub_distrib,mul_sub]

theorem mean_add {X : Type} [Fintype X] (f g : X → ℝ) :
    mean (fun i => f i + g i) = mean f + mean g := by
  unfold mean
  rw [Finset.sum_add_distrib,mul_add]

theorem mean_const {X : Type} [Fintype X] [Nonempty X] (q : ℝ) :
    mean (fun _ : X => q) = q := by
  have hc : (Fintype.card X : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [mean,hc]

theorem mean_disagreement {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) :
    mean (fun p : X × X => (f p.1 - f p.2)^2) =
      2 * mean f * (1 - mean f) := by
  have he (p : X × X) :
      (f p.1-f p.2)^2 = (f p.1 + f p.2) - 2*(f p.1 * f p.2) := by
    rcases hf p.1 with ha|ha <;> rcases hf p.2 with hb|hb <;> rw [ha,hb] <;> ring
  rw [show (fun p : X × X => (f p.1-f p.2)^2) =
      (fun p => (f p.1+f p.2)-2*(f p.1*f p.2)) by exact funext he]
  rw [mean_sub,mean_add,mean_smul,mean_product f f]
  have ha : mean (fun p : X × X => f p.1) = mean f := by
    simpa only [mul_one,mean_const] using mean_product f (fun _ : X => 1)
  have hb : mean (fun p : X × X => f p.2) = mean f := by
    simpa only [one_mul,mean_const] using mean_product (fun _ : X => 1) f
  rw [ha,hb]
  ring

#print axioms mean_two_draws
#print axioms mean_disagreement
#print axioms mean_joint_push
end ToralAbC.Nested.Descent.Shift.Paired.Native
