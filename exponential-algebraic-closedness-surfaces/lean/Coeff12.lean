module
public import Tally12
@[expose] public section
noncomputable section
open Set Polynomial
namespace EAC.ResultI.Count.HP.Path.RealSigns

variable {α : Type} {A : Params α} {f : α → ℝ}

theorem Frac.sum {ι : Type} (s : Finset ι) (g : ι → α → ℝ)
    (h : ∀ i, Frac A (g i)) : Frac A (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regular (A.const 0)
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (h a).add ih

theorem Frac.pow (h : Frac A f) (n : ℕ) : Frac A (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using regular (A.const 1)
  | succ k ih => simp_rw [pow_succ]; exact ih.mul h

/-- A uniform degree bound and total rational coefficient expressions. Each
    coefficient ignores the last real coordinate used for univariate tests. -/
structure Coeffs (A : Params α) (p : α → ℝ[X]) : Prop where
  bd : ∃ d : ℕ, ∀ x, (p x).natDegree ≤ d
  coeff : ∀ i, Frac (up A) (fun z => (p z.1).coeff i)

variable {p q : α → ℝ[X]}

theorem Coeffs.fixed (A : Params α) (r : ℝ[X]) : Coeffs A (fun _ => r) :=
  ⟨⟨r.natDegree,fun _ => le_rfl⟩,fun _ => regular ((up A).const _)⟩

theorem Coeffs.scalar (hf : Frac (up A) (fun z => f z.1)) :
    Coeffs A (fun x => C (f x)) := by
  refine ⟨⟨0,fun x => by simp⟩,fun i => ?_⟩
  by_cases hi : i = 0
  · simpa [hi] using hf
  simp only [coeff_C,hi,ite_false]
  exact regular ((up A).const 0)

theorem Coeffs.add (hp : Coeffs A p) (hq : Coeffs A q) :
    Coeffs A (fun x => p x + q x) := by
  obtain ⟨m,hm⟩ := hp.bd
  obtain ⟨n,hn⟩ := hq.bd
  refine ⟨⟨max m n,fun x => (natDegree_add_le _ _).trans (max_le_max (hm x) (hn x))⟩,?_⟩
  intro i
  simp only [coeff_add]
  exact (hp.coeff i).add (hq.coeff i)

theorem Coeffs.sub (hp : Coeffs A p) (hq : Coeffs A q) :
    Coeffs A (fun x => p x - q x) := by
  obtain ⟨m,hm⟩ := hp.bd
  obtain ⟨n,hn⟩ := hq.bd
  refine ⟨⟨max m n,fun x => (natDegree_sub_le _ _).trans (max_le_max (hm x) (hn x))⟩,?_⟩
  intro i
  simp only [coeff_sub]
  exact (hp.coeff i).sub (hq.coeff i)

theorem Coeffs.mul (hp : Coeffs A p) (hq : Coeffs A q) :
    Coeffs A (fun x => p x * q x) := by
  obtain ⟨m,hm⟩ := hp.bd
  obtain ⟨n,hn⟩ := hq.bd
  refine ⟨⟨m+n,fun x => (natDegree_mul_le).trans (Nat.add_le_add (hm x) (hn x))⟩,?_⟩
  intro i
  simp only [coeff_mul]
  exact Frac.sum (Finset.antidiagonal i)
    (fun j (z : α × ℝ) => (p z.1).coeff j.1 * (q z.1).coeff j.2)
    (fun j => (hp.coeff _).mul (hq.coeff _))

theorem Coeffs.diff (hp : Coeffs A p) : Coeffs A (fun x => derivative (p x)) := by
  obtain ⟨d,h⟩ := hp.bd
  refine ⟨⟨d,fun x => (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h x))⟩,?_⟩
  intro i
  simp only [coeff_derivative]
  exact (hp.coeff _).mul (regular ((up A).const _))

theorem Coeffs.value (hp : Coeffs A p) {t : α × ℝ → ℝ} (ht : Frac (up A) t) :
    Frac (up A) (fun z => (p z.1).eval (t z)) := by
  obtain ⟨d,h⟩ := hp.bd
  have e (z : α × ℝ) := eval_eq_sum_range' (Nat.lt_succ_of_le (h z.1)) (t z)
  simp_rw [e]
  exact Frac.sum (Finset.range (d+1)) (fun i z => (p z.1).coeff i * t z ^ i)
    fun i => (hp.coeff i).mul (ht.pow i)

theorem Coeffs.drop (hp : Coeffs A p) (i : ℕ) :
    Semi A (fun x => (p x).coeff i = 0) :=
  at_zero ((hp.coeff i).eq (regular ((up A).const 0)))

theorem present {u : α × ℝ → ℝ} (hu : Poly A u) :
    ∃ p : α → ℝ[X], Coeffs A p ∧ ∀ x t, u (x,t) = (p x).eval t := by
  induction hu with
  | @coeff f h =>
    exact ⟨fun x => C (f x),Coeffs.scalar (regular (A := up A) (Poly.coeff h)),fun _ _ => by simp⟩
  | var => exact ⟨_,Coeffs.fixed A X,fun _ _ => by simp⟩
  | add _ _ i j =>
    obtain ⟨p,hp,h⟩ := i
    obtain ⟨q,hq,k⟩ := j
    exact ⟨_,hp.add hq,fun x t => by simp [h,k]⟩
  | mul _ _ i j =>
    obtain ⟨p,hp,h⟩ := i
    obtain ⟨q,hq,k⟩ := j
    exact ⟨_,hp.mul hq,fun x t => by simp [h,k]⟩
end EAC.ResultI.Count.HP.Path.RealSigns
end
