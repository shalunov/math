module
public import Squeeze10
@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI.Count.HP.Path
variable {a : ℝ} [Tame] {d : ℕ} {ι : Type} {y : Fin d → H a}

/-- One common Laurent denominator for this finite vanishing sum. -/
theorem translate (s : Finset ι) (v : ι → Row d) (hy : ∀ i, y i ≠ 0) :
    ∃ e : ι → ExpIndex d, ∃ b : H a, b ≠ 0 ∧
      (∀ i ∈ s, mon y (e i) = power (v i) y * b) ∧
      (∀ i j, i ∈ s → j ∈ s → (e i = e j ↔ v i = v j)) := by
  classical
  choose u hu using fun j : Fin d =>
    ((s.image (fun i => -(v i j))).finite_toSet.bddAbove)
  let e := fun i => Finsupp.equivFunOnFinite.symm (fun j => (v i j + u j).toNat)
  have h (i) (hi : i ∈ s) (j) : ((e i j):ℤ) = v i j + u j := by
    have h' : -v i j ≤ u j := hu j (Finset.mem_image_of_mem _ hi)
    change (((v i j + u j).toNat):ℤ) = _
    omega
  refine ⟨e,power u y,power_nz u hy,?_,?_⟩
  · intro i hi
    rw [mon_power,power,power,power,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    change y j ^ ((e i j):ℤ) = _
    rw [h i hi j,zpow_add₀ (hy j)]
  intro i j hi hj
  constructor
  · intro he
    ext l
    have h1 := h i hi l
    rw [he,h j hj l] at h1
    omega
  exact fun hv => by simp [e,hv]

/-- Uniqueness of Laurent coefficients kills the subsum of any one
derivative class, without assuming the minimal-sum conclusion. -/
theorem class_zero (s : Finset ι) (v : ι → Row d) (hy : ∀ i, y i ≠ 0)
    {R : Subalgebra ℂ (H a)} (ha : AlgebraicIndependent R y)
    (c : ι → R) (h : ∑ i ∈ s, (c i).val * power (v i) y = 0)
    (j : ι) (hj : j ∈ s) :
    ∑ i ∈ s.filter (fun i => v i = v j), (c i).val * power (v i) y = 0 := by
  classical
  obtain ⟨e,b,_,he,hin⟩ := translate s v hy
  let Q : MvPolynomial (Fin d) R := ∑ i ∈ s, MvPolynomial.monomial (e i) (c i)
  have hQ : aeval y Q = 0 := by
    rw [show Q = _ from rfl,map_sum]
    apply Eq.trans _ (show (∑ i ∈ s, (c i).val * power (v i) y) * b = 0 by rw [h,zero_mul])
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp),mul_assoc,← he i hi]
    rfl
  have hzero := (algebraicIndependent_iff_injective_aeval.mp ha) (hQ.trans (map_zero _).symm)
  have hz := congrArg (fun p : MvPolynomial (Fin d) R => p.coeff (e j)) hzero
  simp [Q,coeff_monomial] at hz
  have hsum : ∑ i ∈ s.filter (fun i => v i = v j), c i = 0 := by
    rw [Finset.sum_filter]
    exact Eq.trans (Finset.sum_congr rfl fun i hi => by simp only [hin i j hi hj]) hz
  have hmap := congrArg R.val hsum
  rw [map_sum,map_zero] at hmap
  apply Eq.trans _ (show (∑ i ∈ s.filter (fun i => v i = v j), R.val (c i)) *
    power (v j) y = 0 by rw [hmap,zero_mul])
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; rfl
end EAC.ResultI.Count.HP.Path
end
