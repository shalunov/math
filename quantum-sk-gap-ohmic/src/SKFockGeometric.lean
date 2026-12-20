module

public import SKFockOccupations

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal

theorem summable_product_on_fin {n : ℕ} (f : Fin n → ℕ → ℝ)
    (hn : ∀ j m, 0 ≤ f j m) (hs : ∀ j, Summable (f j)) :
    Summable (fun q : Fin n → ℕ => ∏ j, f j (q j)) := by
  induction n with
  | zero =>
    exact (hasSum_fintype _).summable
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => ℕ)
    apply e.summable_iff.mp
    have ht := ih (fun j => f j.succ) (fun j => hn j.succ) (fun j => hs j.succ)
    have h := (hs 0).mul_of_nonneg ht (hn 0) (fun q => Finset.prod_nonneg fun j _ => hn j.succ (q j))
    refine h.congr ?_
    intro q
    change f 0 q.1 * (∏ j : Fin n, f j.succ (q.2 j)) = ∏ j, f j ((e q) j)
    rw [Fin.prod_univ_succ]
    rfl

theorem summable_product_on_finite {L : Type*} [Fintype L] (f : L → ℕ → ℝ)
    (hn : ∀ j m, 0 ≤ f j m) (hs : ∀ j, Summable (f j)) :
    Summable (fun q : L → ℕ => ∏ j, f j (q j)) := by
  classical
  let e := (Fintype.equivFin L).symm
  let e' := Equiv.piCongrLeft (fun _ : L => ℕ) e
  apply e'.summable_iff.mp
  refine (summable_product_on_fin (fun j => f (e j)) (fun j => hn (e j))
    (fun j => hs (e j))).congr ?_
  intro q
  change (∏ j, f (e j) (q j)) = ∏ j, f j (e' q j)
  apply Finset.prod_equiv e (by simp)
  intro j _
  simp [e']

theorem free_gibbs_summable {L : Type*} [Fintype L] (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (t : ℝ) (ht : 0 < t) : Summable (fun q : Index L => Real.exp (-t * energy Ω q)) := by
  let f (j : L) (n : ℕ) := (Real.exp (-t * Ω j))^n
  have hp := summable_product_on_finite f (fun j _ => by dsimp [f]; positivity)
    (fun j => summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.2 (by nlinarith [mul_pos ht (hΩ j)])))
  have hs : Summable (fun _ : Bool => (1 : ℝ)) := (hasSum_fintype _).summable
  refine (hs.mul_of_nonneg hp (fun _ => zero_le_one)
    (fun q => Finset.prod_nonneg (fun j _ => by dsimp [f]; positivity))).congr ?_
  intro q
  rw [one_mul, energy, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  change (Real.exp (-t * Ω j))^(q.2 j) = _
  rw [← Real.exp_nat_mul]
  congr 1
  ring

end SKFock

#print axioms SKFock.summable_product_on_finite
#print axioms SKFock.free_gibbs_summable
