import IUA41Oct
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Pointwise

noncomputable section
open InvariantsUniversality.JPCube (Cantor fairHaar boolXor)
attribute [local instance] boolXor
namespace IUA41


theorem cancel2 (x : Cantor) : x + x = 0 := by
  funext n
  change (if x n then !(x n) else x n) = false
  cases x n <;> rfl

theorem cancel_left (x y : Cantor) : x + (x + y) = y := by
  rw [← add_assoc, cancel2, zero_add]

theorem cancel_right (x y : Cantor) : x + y + y = x := by
  rw [add_assoc, cancel2, add_zero]

instance boolTop : IsTopologicalAddGroup Bool where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

structure Operator where
  run : Cantor → Cantor
  add : ∀ u v, run (u+v) = run u + run v
  continuous : Continuous run

def Operator.reindex (e : Equiv.Perm ℕ) : Operator where
  run v n := v (e n)
  add _ _ := rfl
  continuous := continuous_pi fun n => continuous_apply (e n)

/-- A group of finite coefficients containing every chosen operator.
Nonzero scalars permute it on either side. -/
abbrev Coeff (ι : Type) := ι × Oct → Oct

namespace Coeff
open Oct
variable {ι : Type} [Fintype ι]

def mix (p : ι → Operator) (a : Coeff ι) (v : Cantor) : Cantor :=
  ∑ i : ι × Oct, scale (a i) ((p i.1).run (scale i.2 v))

variable (p : ι → Operator)

theorem plus (a b : Coeff ι) (v : Cantor) :
    mix p (a+b) v = mix p a v + mix p b v := by
  simp only [mix, Pi.add_apply, scale_add, Finset.sum_add_distrib]

theorem zero (v : Cantor) : mix p 0 v = 0 := by
  simp [mix, scale_zero]

theorem additive (a : Coeff ι) (v w : Cantor) :
    mix p a (v+w) = mix p a v + mix p a w := by
  unfold mix
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_scale, add_scale i.2 v w, (p i.1).add]

theorem cont (a : Coeff ι) : Continuous (mix p a) := by
  unfold mix
  apply continuous_finsetSum
  intro i _
  exact (continuous_scale _).comp ((p i.1).continuous.comp (continuous_scale i.2))

theorem single (j : ι) : ∃ a, ∀ v, mix p a v = (p j).run v := by
  classical
  refine ⟨fun i => if i = (j,one) then one else 0, ?_⟩
  intro v
  unfold mix
  rw [Finset.sum_eq_single (j,one)]
  · simp only [ite_true, scale_one]
  · intro i _ h
    simp [h, scale_zero]
  · simp

def left (b : Oct) (a : Coeff ι) : Coeff ι := fun i => mul b (a i)

omit [Fintype ι] in
theorem left_bij (b : Oct) (h : b ≠ 0) : Function.Bijective (left (ι := ι) b) := by
  obtain ⟨c,hc⟩ := nzInv b h
  have l (a : Coeff ι) : left c (left b a) = a := by
    funext i; simp only [left, ← assoc, comm c b, hc, unital]
  have r (a : Coeff ι) : left b (left c a) = a := by
    funext i; simp only [left, ← assoc, hc, unital]
  exact ⟨Function.LeftInverse.injective l, Function.RightInverse.surjective r⟩

theorem left_rule (b : Oct) (a : Coeff ι) (v : Cantor) :
    mix p (left b a) v = scale b (mix p a v) := by
  let f : Cantor →+ Cantor :=
    { toFun := scale b, map_add' := add_scale b, map_zero' := by
        have h := add_scale b 0 0
        rw [zero_add] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm) }
  change _ = f _
  unfold mix
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact scale_mul b (a i) _

def perm (b : Oct) (h : b ≠ 0) : Equiv.Perm (ι × Oct) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (mul_bij b h))

def right (b : Oct) (a : Coeff ι) : Coeff ι :=
  if h : b = 0 then 0 else fun i => a ((perm b h).symm i)

omit [Fintype ι] in
theorem right_bij (b : Oct) (h : b ≠ 0) : Function.Bijective (right (ι := ι) b) := by
  let f := fun a : Coeff ι => fun i => a (perm b h i)
  have l (a : Coeff ι) : f (right b a) = a := by
    funext i; simp [f, right, h]
  have r (a : Coeff ι) : right b (f a) = a := by
    funext i; simp [f, right, h]
  exact ⟨Function.LeftInverse.injective l, Function.RightInverse.surjective r⟩

theorem right_rule (b : Oct) (a : Coeff ι) (v : Cantor) :
    mix p (right b a) v = mix p a (scale b v) := by
  by_cases h : b = 0
  · subst b
    rw [right, dite_eq_left rfl, zero, scale_zero]
    have e := additive p a 0 0
    rw [zero_add] at e
    exact (add_left_cancel (e.symm.trans (add_zero _).symm)).symm
  unfold mix
  rw [← Equiv.sum_comp (perm b h : Equiv.Perm (ι × Oct))]
  apply Finset.sum_congr rfl
  intro i _
  simp only [right, dite_eq_right h, Equiv.symm_apply_apply]
  change scale (a i) ((p i.1).run (scale (mul b i.2) v)) = _
  rw [comm b i.2, scale_mul]

end Coeff
end IUA41
