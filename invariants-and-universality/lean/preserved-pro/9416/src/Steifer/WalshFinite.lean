import Mathlib.Algebra.BigOperators.Field
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Set Finset Function
open scoped BigOperators Classical

namespace InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

section Spread
variable {M : Type*} [DecidableEq M]

noncomputable def transportedSupport (C : Finset M) (p : Fin 64 → Equiv.Perm M) : Finset M :=
  Finset.univ.biUnion fun i => C.image (p i)

noncomputable def childCoefficient (C : Finset M) (p : Fin 64 → Equiv.Perm M)
    (a : M → ℝ) (i : Fin 64) (t : M) : ℝ :=
  if (p i).symm t ∈ C then a ((p i).symm t) else 0

/-- At an output monomial of colour c, the i = c summand is the
exceptional direction. Weighted Cauchy–Schwarz uses reciprocal
weights whose sum is 1 + 63/63. -/
private noncomputable def columnWeight (c i : Fin 64) : ℝ :=
  1 + if i = c then 0 else 62

private theorem columnBound (c : Fin 64) (v : Fin 64 → ℝ) :
    (∑ i, v i)^2 ≤ 2 * ∑ i, columnWeight c i * (v i)^2 := by
  let w (i : Fin 64) : ℝ := 1/63 + if i = c then 62/63 else 0
  have hw : (∑ i, w i) = 2 := by
    unfold w
    rw [Finset.sum_add_distrib]
    norm_num [nsmul_eq_mul]
  rw [← hw]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    by_cases h : i = c <;> norm_num [w, h]
  · intro i _
    apply mul_nonneg _ (sq_nonneg _)
    by_cases h : i = c <;> norm_num [columnWeight, h]
  · intro i _
    apply le_of_eq
    by_cases h : i = c <;> simp only [w, columnWeight, h, ↓reduceIte] <;> ring

/-- A direction matching the input colour changes away from it.
The other 63 directions all change to their respective colours.
Thus the weights incident to each input sum to 63 + 63. -/
theorem actualSteifer_finiteColourCoefficientVariance
    (C : Finset M) (p : Fin 64 → Equiv.Perm M) (a : M → ℝ)
    (c : M → Fin 64) (switch : ∀ i u, i = c (p i u) ↔ i ≠ c u) :
    (∑ t ∈ transportedSupport C p, (∑ i : Fin 64, childCoefficient C p a i t)^2) ≤
      252 * ∑ u ∈ C, a u^2 := by
  let D := transportedSupport C p
  have hrow (i : Fin 64) :
      (∑ t ∈ D, columnWeight (c t) i * (childCoefficient C p a i t)^2) =
        ∑ u ∈ C, columnWeight (c (p i u)) i * a u^2 := by
    have hsub : C.image (p i) ⊆ D :=
      fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,h⟩
    rw [← Finset.sum_subset hsub (f := fun t => columnWeight (c t) i *
      (childCoefficient C p a i t)^2) (by
        intro t _ ht
        have hn : (p i).symm t ∉ C := fun h =>
          ht (Finset.mem_image.mpr ⟨_,h,(p i).apply_symm_apply t⟩)
        simp [childCoefficient,hn])]
    rw [Finset.sum_image (p i).injective.injOn]
    exact Finset.sum_congr rfl fun u hu => by simp [childCoefficient,hu]
  have hcol (u : M) : (∑ i, columnWeight (c (p i u)) i) = 126 := by
    have h (i : Fin 64) : columnWeight (c (p i u)) i =
        1 + if i = c u then (62 : ℝ) else 0 := by
      by_cases hi : i = c u
      · have hne : i ≠ c (p i u) := fun h => ((switch i u).mp h) hi
        rw [columnWeight,ite_eq_right hne,ite_eq_left hi]
      · rw [columnWeight,ite_eq_left ((switch i u).mpr hi),ite_eq_right hi]
    simp_rw [h]
    rw [Finset.sum_add_distrib]
    norm_num
  calc
    _ ≤ ∑ t ∈ D, 2 * ∑ i, columnWeight (c t) i * (childCoefficient C p a i t)^2 :=
      Finset.sum_le_sum fun t _ => columnBound (c t) (fun i => childCoefficient C p a i t)
    _ = 2 * ∑ i, ∑ u ∈ C, columnWeight (c (p i u)) i * a u^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [hrow]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hcol]
      rw [← Finset.mul_sum]
      ring
end Spread

section Cube
variable {I : Type*}

private noncomputable def signBit (b : Bool) : ℝ :=
  if b then -1 else 1

noncomputable def walshFinite (K : Finset I) (x : I → Bool) : ℝ :=
  ∏ i ∈ K, signBit (x i)

theorem walshFinite_under_panel_embedding {J : Type*} (e : I ↪ J) (K : Finset I) (x : J → Bool) :
    walshFinite (K.map e) x = walshFinite K (x ∘ e) :=
  Finset.prod_map K e _

noncomputable def actualIndicatorWord (U : Set (I → Bool)) [DecidablePred (· ∈ U)]
    (x : I → Bool) : ℝ := if x ∈ U then 1 else 0

variable [Fintype I] [DecidableEq I]

noncomputable def actualFiniteDensity (U : Set (I → Bool)) [DecidablePred (· ∈ U)] : ℝ :=
  (∑ x, actualIndicatorWord U x) / Fintype.card (I → Bool)

noncomputable def actualWalshCoefficient (f : (I → Bool) → ℝ) (K : Finset I) : ℝ :=
  (∑ x, f x * walshFinite K x) / Fintype.card (I → Bool)

/-- Sum over the monomials. A coordinate on which the two inputs
differ gives a zero factor in the product. -/
private theorem walshKernel (x y : I → Bool) :
    (∑ K : Finset I, walshFinite K x * walshFinite K y) =
      if x = y then (Fintype.card (I → Bool) : ℝ) else 0 := by
  let f (i : I) := signBit (x i) * signBit (y i)
  have h : (∏ i, (f i + 1)) = ∑ K : Finset I, walshFinite K x * walshFinite K y := by
    rw [Fintype.prod_add f (fun _ => 1)]
    simp only [f, Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, walshFinite]
  rw [← h]
  by_cases hxy : x = y
  · subst y
    have hh (i : I) : f i + 1 = 2 := by unfold f; cases x i <;> norm_num [signBit]
    simp_rw [hh]
    simp
  · rw [ite_eq_right hxy]
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact hxy (funext hn)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    unfold f
    cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at hi <;> norm_num [signBit]

/-- Sum over the input bits. Each coordinate contributes two for
matching characters, zero for differing characters. -/
private theorem walshOrthogonality (K L : Finset I) :
    (∑ x : I → Bool, walshFinite K x * walshFinite L x) =
      if K = L then (Fintype.card (I → Bool) : ℝ) else 0 := by
  let f (i : I) (b : Bool) :=
    (if i ∈ K then signBit b else 1) * (if i ∈ L then signBit b else 1)
  have h : (∏ i, ∑ b, f i b) = ∑ x : I → Bool, walshFinite K x * walshFinite L x := by
    rw [Fintype.prod_sum f]
    apply Finset.sum_congr rfl
    intro x _
    unfold f walshFinite
    rw [Finset.prod_mul_distrib,Fintype.prod_ite_mem,Fintype.prod_ite_mem]
  rw [← h]
  by_cases hKL : K = L
  · subst L
    have hh (i : I) : (∑ b, f i b) = 2 := by
      by_cases hi : i ∈ K <;> norm_num [Fintype.sum_bool,f,hi,signBit]
    simp_rw [hh]
    simp
  · rw [ite_eq_right hKL]
    obtain ⟨i,hi⟩ : ∃ i, ¬(i ∈ K ↔ i ∈ L) := by
      by_contra! hn
      exact hKL (Finset.ext hn)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hk : i ∈ K <;> by_cases hl : i ∈ L <;>
      simp [hk,hl] at hi <;> norm_num [Fintype.sum_bool,f,hk,hl,signBit]

theorem actualFiniteWalshExpansion (f : (I → Bool) → ℝ) (x : I → Bool) :
    f x = ∑ K : Finset I, actualWalshCoefficient f K * walshFinite K x := by
  let N : ℝ := Fintype.card (I → Bool)
  have hn : N ≠ 0 := by unfold N; positivity
  symm
  unfold actualWalshCoefficient
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, walshKernel]
  simp only [mul_ite, mul_zero, Fintype.sum_ite_eq']
  exact mul_div_cancel_right₀ (f x) hn

theorem actualSparseWalshEnergy (D : Finset (Finset I)) (a : Finset I → ℝ) :
    (∑ x : I → Bool, (∑ K ∈ D, a K * walshFinite K x)^2) /
      (Fintype.card (I → Bool) : ℝ) = ∑ K ∈ D, a K ^ 2 := by
  let N : ℝ := Fintype.card (I → Bool)
  have hn : N ≠ 0 := by unfold N; positivity
  apply (div_eq_iff hn).mpr
  rw [Finset.sum_mul]
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro K hK
  rw [Finset.sum_comm]
  have h (L : Finset I) :
      (∑ x, a K * walshFinite K x * (a L * walshFinite L x)) =
        if K = L then a K * a L * N else 0 := by
    simp_rw [mul_mul_mul_comm (a K) _ (a L), ← Finset.mul_sum, walshOrthogonality]
    rw [mul_ite, mul_zero]
  simp_rw [h]
  rw [Finset.sum_ite_eq,ite_eq_left hK]

theorem actualFiniteIndicatorWalshVariance (U : Set (I → Bool)) [DecidablePred (· ∈ U)] :
    (∑ K ∈ (Finset.univ : Finset (Finset I)).erase ∅,
      (actualWalshCoefficient (actualIndicatorWord U) K)^2) =
        actualFiniteDensity U * (1-actualFiniteDensity U) := by
  let f := actualIndicatorWord U
  let a := actualWalshCoefficient f
  have he (x : I → Bool) : (∑ K, a K * walshFinite K x) = f x :=
    (actualFiniteWalshExpansion f x).symm
  have hSquare (x : I → Bool) : f x ^ 2 = f x := by
    by_cases hx : x ∈ U <;> simp [f,actualIndicatorWord,hx]
  have hZero : a ∅ = actualFiniteDensity U := by
    simp [a,f,actualWalshCoefficient,actualFiniteDensity,walshFinite]
  have hParseval := actualSparseWalshEnergy Finset.univ a
  simp_rw [he,hSquare] at hParseval
  have hTotal := Finset.sum_erase_add (Finset.univ : Finset (Finset I))
    (fun K => a K ^ 2) (Finset.mem_univ ∅)
  rw [hZero,← hParseval] at hTotal
  change (∑ K ∈ (Finset.univ : Finset (Finset I)).erase ∅, (a K)^2) +
    (actualFiniteDensity U)^2 = actualFiniteDensity U at hTotal
  change (∑ K ∈ (Finset.univ : Finset (Finset I)).erase ∅, (a K)^2) = _
  linarith

end Cube

end InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

#print axioms InvariantsUniversality.SmoothFiber9416.SteiferActualColumns.actualSteifer_finiteColourCoefficientVariance
#print axioms InvariantsUniversality.SmoothFiber9416.SteiferActualColumns.actualFiniteIndicatorWalshVariance
