module
public import EACTightTorsionSpan2A

/-!
# Theorem 2A. Independence from separating torsion tests

For finitely many entries, it is enough to separate one distinguished
index from the others after taking an arbitrary fixed positive power.
The separation can depend on the finite forbidden set.
-/
@[expose] public section
noncomputable section
open Set Filter
namespace EAC.Theorem2A
variable {ι κ H : Type} {U : Ultrafilter ι}

theorem separated_torsion_tests [Fintype κ] {a : κ} {t : H → κ → Ultra U}
    (ht : ∀ g i, TorsionSample (t g i))
    (sep : ∀ D : ℕ, D ≠ 0 → ∀ T : Finset (Ultra U), ∃ g, ∀ j, j ≠ a →
      (t g j / t g a)^D ∉ T) {c : κ → Ultra U}
    (h : ∀ g, ∑ i, c i * t g i = 0) : c a = 0 := by
  classical
  by_contra ha
  obtain ⟨b,hb,hc,hrel⟩ := torsion_test_coefficients ha ht h
  obtain ⟨s,hs,q,hq⟩ := torsion_common_generators hc
  let W : Finset (κ × s) := Finset.univ
  let D := W.card.factorial
  let T := (s ×ˢ s).image (fun p => (p.1/p.2)^D)
  obtain ⟨g,hg⟩ := sep D (Nat.factorial_ne_zero _) T
  let z (p : κ × s) := (p.2 : Ultra U) * t g p.1
  let r (p : κ × s) := q p.1 p.2
  have hz (p : κ × s) (_ : p ∈ W) : TorsionSample (z p) :=
    (hs _ p.2.property).mul (ht g p.1)
  have row (i : κ) : (∑ k : s, (r (i,k) : Ultra U) * z (i,k)) = b i * t g i := by
    rw [← hq i,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
  have hr : (∑ p ∈ W, (r p : Ultra U) * z p) = 0 := by
    unfold W
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_congr rfl fun i _ => row i).trans (hrel g)
  have he : ∀ p ∈ W, ∀ v ∈ W, p.1 = a → v.1 ≠ a → z p ^ D ≠ z v ^ D := by
    rintro ⟨i,u⟩ _ ⟨j,v⟩ _ (rfl : i = a) (hj : j ≠ i) h'
    refine hg j hj (Finset.mem_image.mpr ⟨(u,v),
      Finset.mem_product.mpr ⟨u.property,v.property⟩,?_⟩)
    change ((u : Ultra U)/(v : Ultra U))^D = (t g j/t g i)^D
    rw [div_pow,div_pow,div_eq_div_iff (pow_ne_zero _ (hs _ v.property).ne)
      (pow_ne_zero _ (ht g i).ne)]
    rw [mul_comm ((t g j)^D)]
    exact (mul_pow (u : Ultra U) (t g i) D).symm.trans
      (h'.trans (mul_pow (v : Ultra U) (t g j) D))
  have hv := sampled_torsion_part W r hz hr (fun p => p.1 = a) he
  unfold W at hv
  rw [Finset.sum_filter,Fintype.sum_prod_type] at hv
  have hh (i : κ) : (∑ k : s, if i = a then (r (i,k) : Ultra U) * z (i,k) else 0) =
      if i = a then b i * t g i else 0 := by
    by_cases hi : i = a
    · simpa only [hi,ite_true] using row a
    simp only [hi,ite_false,Finset.sum_const_zero]
  have hzero : (∑ i, if i = a then b i * t g i else 0) = 0 :=
    (Finset.sum_congr rfl (fun i _ => hh i)).symm.trans hv
  exact mul_ne_zero hb (ht g a).ne (by simpa using hzero)

end EAC.Theorem2A
end
