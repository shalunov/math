import IUCubicCore

/-!
# Finite coordinate expansion for the cubic test

Group the ordered triples by induction on the finite set of indices. This
avoids dividing by any orbit size, in particular in characteristics 2 and 3.
-/

noncomputable section

namespace IUCubic

variable {K I : Type*} [Field K]

section Grouping

variable {M : Type*} [AddCommGroup M] [Module K M]

private theorem six_shuffle (a b c d e f : M) :
    (a + b + c) + (d + e + f) = (a + b) + (c + f) + (e + d) := by
  ac_rfl

private theorem square_mem (S : Submodule K M) (f : I → I → M)
    (diag : ∀ i, f i i ∈ S) (pair : ∀ i j, f i j + f j i ∈ S) (s : Finset I) :
    (∑ i ∈ s, ∑ j ∈ s, f i j) ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h := S.add_mem (diag i) (S.add_mem (S.sum_mem (t := s) (fun j _ => pair i j)) ih)
    simp only [Finset.sum_insert hi, Finset.sum_add_distrib] at h ⊢
    simpa only [add_assoc] using h

private theorem cube_mem (S : Submodule K M) (f : I → I → I → M)
    (diag : ∀ i, f i i i ∈ S)
    (twice : ∀ i j, f i i j + f i j i + f j i i ∈ S)
    (six : ∀ i j k, (f i j k + f j i k + f j k i) + (f i k j + f k i j + f k j i) ∈ S)
    (s : Finset I) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, f i j k) ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs := square_mem S (fun j k => f i j k + f j i k + f j k i)
      (fun j => by simpa only [add_assoc, add_comm, add_left_comm] using twice j i)
      (six i) s
    have h := S.add_mem (diag i)
      (S.add_mem (S.sum_mem (t := s) (fun j _ => twice i j)) (S.add_mem hs ih))
    simp only [Finset.sum_insert hi, Finset.sum_add_distrib] at h ⊢
    simpa only [add_assoc, add_comm, add_left_comm] using h

end Grouping

section CyclicDifference

variable {M : Type*} [AddCommGroup M] [Module K M]

/-- Jacobi writes the cyclic sum in terms of differences between available
positions only. No difference involving an unavailable term is used. -/
private theorem cyclic_difference (S : Submodule K M) (u v w : M) (a b c : K)
    (jac : a + b + c = 0)
    (ab : a ≠ 0 → b ≠ 0 → u - v ∈ S)
    (bc : b ≠ 0 → c ≠ 0 → v - w ∈ S)
    (ca : c ≠ 0 → a ≠ 0 → w - u ∈ S) :
    a • u + b • v + c • w ∈ S := by
  by_cases ha : a = 0
  · rw [ha, zero_add] at jac
    have hc := eq_neg_of_add_eq_zero_right jac
    rw [ha, zero_smul, zero_add, hc, neg_smul, ← sub_eq_add_neg, ← smul_sub]
    by_cases hb : b = 0
    · simp [hb]
    exact S.smul_mem b (bc hb (by rw [hc]; exact neg_ne_zero.mpr hb))
  · have hv : b • (v - u) ∈ S := by
      by_cases hb : b = 0
      · simp [hb]
      exact S.smul_mem b (by simpa only [neg_sub] using S.neg_mem (ab ha hb))
    have hw : c • (w - u) ∈ S := by
      by_cases hc : c = 0
      · simp [hc]
      exact S.smul_mem c (ca hc ha)
    rw [add_assoc] at jac
    rw [eq_neg_of_add_eq_zero_left jac, neg_smul, add_smul, neg_add_rev]
    simp only [smul_sub] at hv hw
    simpa only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using S.add_mem hv hw

end CyclicDifference

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Finite restriction of the expanded triple bracket belongs to the printed
coordinate-pair span. The index type itself need not be finite. -/
theorem cyclic_mem (S : Set (V → V → K)) (s : Finset I) (a : I → Module.Dual K V)
    (c : I → I → I → K)
    (diag : ∀ i k, c i i k = 0)
    (skew : ∀ i j k, c j i k = -c i j k)
    (jac : ∀ i j k, c i j k + c j k i + c k i j = 0)
    (edge : ∀ i j k, c i j k ≠ 0 → wedge (a i) (a j) ∈ S) :
    (fun x y t => ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, a i x * a j y * a k t * c i j k) ∈ J S := by
  let f : I → I → I → V → V → V → K :=
    fun i j k x y t => a i x * a j y * a k t * c i j k
  have vanish (i k : I) : f i i k = 0 := by
    funext x y t
    simp [f, diag]
  have pair (i j k : I) :
      f i j k + f j i k = c i j k • term (a i) (a j) (a k) := by
    funext x y t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f, term, wedge, skew i j k]
    ring
  have diff (i j k : I) (h : c i j k ≠ 0) (g : c j k i ≠ 0) :
      term (a i) (a j) (a k) - term (a j) (a k) (a i) ∈ J S :=
    Submodule.subset_span (Gen.diff (edge i j k h) (edge j k i g))
  have hsum : (fun x y t => ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, a i x * a j y * a k t * c i j k) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, f i j k := by
    funext x y t
    simp only [Finset.sum_apply, f]
  rw [hsum]
  apply cube_mem
  · intro i
    rw [vanish]
    exact (J S).zero_mem
  · intro i j
    rw [vanish, zero_add, pair]
    by_cases h : c i j i = 0
    · simp [h]
    exact (J S).smul_mem _ (Submodule.subset_span (Gen.left (edge i j i h)))
  · intro i j k
    rw [six_shuffle, pair, pair, pair]
    exact cyclic_difference (J S) _ _ _ _ _ _ (jac i j k)
      (diff i j k) (diff j k i) (diff k i j)

end IUCubic
