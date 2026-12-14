module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Sets
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Lattice.Nat
public import DiscrepancyGrowth

@[expose] public section

/-! # Positive discrepancy: exact criterion and sharp growth

An edge is split evenly by the red set R if exactly half its vertices
belong to R. The obstruction and the matrix test use independent data:
no hypergraph occurs in the latter and no matrix in the former.
-/

namespace UniformDiscrepancy

open Matrix Filter
open scoped Topology

/-- There is a finite family of m distinct N-element sets with no common bisection. -/
def Obstruction (N m : ℕ) : Prop :=
  ∃ (V : Type) (_ : DecidableEq V) (U : Finset V) (E : Finset (Finset V)),
    E.card = m ∧ (∀ e ∈ E, e ⊆ U) ∧ (∀ e ∈ E, e.card = N) ∧
      ∀ R ⊆ U, ∃ e ∈ E, 2 * (R ∩ e).card ≠ N

/-- Minimum number of edges in an N-uniform hypergraph of positive discrepancy. -/
noncomputable def f (N : ℕ) : ℕ := if N = 0 then 0 else sInf {m | Obstruction N m}

/-- Multiplication by d clears the denominators of this nonnegative rational vector. -/
def Clears {J : Type} (p : J → ℚ) (d : ℕ) : Prop :=
  ∃ w : J → ℕ, ∀ j, (w j : ℚ) = (d : ℚ) * p j

/-- For a positive d, some nonsingular binary square matrix of order at most s
has a strictly positive inverse image of the all-ones vector with least common
denominator d. Matrix entries are natural numbers bounded by one. -/
def Occurs (s d : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
    (D : J → J → ℕ), Fintype.card J ≤ s ∧
    let A : Matrix J J ℤ := Matrix.of fun i j => (D i j : ℤ)
    let p := (A.map (Int.castRingHom ℚ))⁻¹ *ᵥ (fun _ => (1 : ℚ))
    (∀ i j, D i j ≤ 1) ∧ A.det ≠ 0 ∧ (∀ j, 0 < p j) ∧
      Clears p d ∧ ∀ m, Clears p m → d ∣ m

/-- A nonnegative rational solution of Bx = 1. -/
def Solves {I J : Type} [Fintype J] (B : I → J → ℕ) (x : J → ℚ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, (B i j : ℚ) * x j = 1

/-- At most s rows, any finite number of columns. There must be a unique
nonnegative rational solution, of least common denominator d. -/
def Rectangular (s d : ℕ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I)
    (B : I → J → ℕ) (x : J → ℚ), Fintype.card I ≤ s ∧ (∀ i j, B i j ≤ 1) ∧
    Solves B x ∧ (∀ y, Solves B y → y = x) ∧
    Clears x d ∧ ∀ m, Clears x m → d ∣ m

/-- Minimum number of rows realizing the given positive denominator. -/
noncomputable def t (d : ℕ) : ℕ :=
  if d = 0 then 0 else sInf {s | 0 < s ∧ Rectangular s d}

/-- Least positive integer that does not divide n. All three minima are
assigned the harmless value zero at zero. -/
noncomputable def firstMissing (n : ℕ) : ℕ :=
  if n = 0 then 0 else sInf {d | 0 < d ∧ ¬ d ∣ n}

private lemma minimum_of {S : Set ℕ} {m : ℕ} (hm : m ∈ S)
    (hl : ∀ k, k ∈ S → m ≤ k) : sInf S = m :=
  le_antisymm (Nat.sInf_le hm) (hl _ (Nat.sInf_mem ⟨m, hm⟩))

private lemma f_bridge : f = BinaryDiscrepancy.f := by
  funext n
  by_cases hn : n = 0
  · simp [hn, f, BinaryDiscrepancy.f]
  rw [f, ite_eq_right hn]
  obtain ⟨h, hl⟩ := BinaryDiscrepancy.extremal_number (Nat.pos_of_ne_zero hn)
  exact minimum_of h hl

private lemma occurs_iff {s d : ℕ} (hs : 0 < s) (hd : 0 < d) :
    Occurs s d ↔ BinaryDiscrepancy.t d ≤ s :=
  (BinaryDiscrepancy.t_iff_inverse hd hs).symm

private lemma rectangular_iff {s d : ℕ} (hs : 0 < s) (hd : 0 < d) :
    Rectangular s d ↔ BinaryDiscrepancy.t d ≤ s := by
  constructor
  · rintro ⟨I, J, _, _, _, B, x, hk, hb, hx, hu, hc, hd'⟩
    have h : BinaryDiscrepancy.ExactDenominator B d :=
      ⟨hd, Set.univ, x, ⟨hx.1, fun _ e => False.elim (e trivial), hx.2⟩,
       fun y hy => hu y ⟨hy.1, hy.2.2⟩, hc, hd'⟩
    obtain ⟨w, hw⟩ := h.exists_ray
    exact (BinaryDiscrepancy.t_iff hd hs).mpr (BinaryDiscrepancy.admit_ray hk hb hw)
  intro ht
  obtain ⟨J, inst, _, hJ, D, hk, hD⟩ := (BinaryDiscrepancy.t_iff_inverse hd hs).mp ht
  obtain ⟨_, _, x, hx, _, hc, hd'⟩ := hD.realizes hd
  refine ⟨J, J, inst, inst, hJ, D, x, hk, hD.1, ⟨hx.1, hx.2.2⟩, ?_, hc, hd'⟩
  intro y hy
  exact (Matrix.mulVec_injective_iff.mpr
    (Matrix.linearIndependent_cols_of_det_ne_zero (BinaryDiscrepancy.rat_unit hD.2.1).ne_zero))
    ((BinaryDiscrepancy.solution_mulVec.mpr hy.2).trans
      (BinaryDiscrepancy.solution_mulVec.mpr hx.2.2).symm)

private lemma t_bridge : t = BinaryDiscrepancy.t := by
  funext d
  by_cases hd : d = 0
  · simp [hd, t, BinaryDiscrepancy.t]
  rw [t, ite_eq_right hd]
  have hp := Nat.pos_of_ne_zero hd
  have hs := (BinaryDiscrepancy.t_spec hp).1
  exact minimum_of ⟨hs, (rectangular_iff hs hp).mpr le_rfl⟩
    (fun _ h => (rectangular_iff h.1 hp).mp h.2)

private lemma missing_bridge : firstMissing = BinaryDiscrepancy.firstMissing := by
  funext n
  by_cases hn : n = 0
  · simp [hn, firstMissing, BinaryDiscrepancy.firstMissing]
  rw [firstMissing, ite_eq_right hn]
  obtain ⟨hp, hn', h⟩ := BinaryDiscrepancy.firstMissing_spec (Nat.pos_of_ne_zero hn)
  exact minimum_of ⟨hp, hn'⟩ (fun d hd => h d hd.1 hd.2)

/-- The test for all edge sizes. Every family with at most s edges can be
bisected exactly when N is divisible by 2d for each eligible denominator d. -/
theorem exact_criterion {N s : ℕ} (hn : 0 < N) (hs : 0 < s) :
    (¬ ∃ m ≤ s, Obstruction N m) ↔ ∀ d, 0 < d → Occurs s d → 2 * d ∣ N := by
  change (¬ ∃ m ≤ s, BinaryDiscrepancy.PositiveDiscrepancy N m) ↔ _
  rw [BinaryDiscrepancy.hypergraph_criterion hs hn,
    ← BinaryDiscrepancy.all_sizes hs hn, BinaryDiscrepancy.exact_test hs hn]
  exact ⟨fun h d hd h' => h d hd ((occurs_iff hs hd).mp h'),
    fun h d hd h' => h d hd ((occurs_iff hs hd).mpr h')⟩

/-- Allowing rectangular matrices or zeros in the solution does not lower
the minimum row count. Every positive denominator occurs. -/
theorem matrix_reduction {s d : ℕ} (hs : 0 < s) (hd : 0 < d) :
    0 < t d ∧ (Rectangular s d ↔ t d ≤ s) ∧ (Occurs s d ↔ t d ≤ s) := by
  rw [t_bridge]
  exact ⟨(BinaryDiscrepancy.t_spec hd).1, rectangular_iff hs hd, occurs_iff hs hd⟩

/-- The edge minimum is attained. For even edge size 2n it is the smallest
row count realizing a denominator that fails to divide n. -/
theorem exact_minimum {n : ℕ} (hn : 0 < n) :
    Obstruction n (f n) ∧ (∀ m, Obstruction n m → f n ≤ m) ∧
    (∃ d, 0 < d ∧ ¬ d ∣ n ∧ t d = f (2 * n)) ∧
    ∀ d, 0 < d → ¬ d ∣ n → f (2 * n) ≤ t d := by
  rw [f_bridge, t_bridge]
  obtain ⟨hp, hl⟩ := BinaryDiscrepancy.extremal_number hn
  exact ⟨hp, hl, BinaryDiscrepancy.exact_minimum hn⟩

/-- A gcd identity and the sum inequality for every pair of positive sizes. -/
theorem gcd_and_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    f (Nat.gcd a b) = min (f a) (f b) ∧ min (f a) (f b) ≤ f (a + b) := by
  rw [f_bridge]
  exact BinaryDiscrepancy.gcd_and_sum ha hb

/-- Sharp growth of the minimum order over every positive denominator, not
just a subsequence of special denominators. Logarithms are natural. -/
theorem denominator_limit :
    Tendsto (fun d : ℕ => (t d : ℝ) * Real.log (Real.log d) / Real.log d) atTop (𝓝 2) := by
  rw [t_bridge]
  exact BinaryDiscrepancy.denominator_limit

/-- For even edge size 2n, the normalization uses the first nondivisor of n.
It is this nondivisor, not merely the edge size, that must tend to infinity. -/
theorem discrepancy_limit {α : Type*} {F : Filter α} (n : α → ℕ)
    (h : Tendsto (fun x => firstMissing (n x)) F atTop) :
    Tendsto (fun x => (f (2 * n x) : ℝ) * Real.log (Real.log (firstMissing (n x))) /
      Real.log (firstMissing (n x))) F (𝓝 2) := by
  rw [missing_bridge] at h
  rw [f_bridge, missing_bridge]
  exact BinaryDiscrepancy.discrepancy_limit n h

/-- The same leading constant when using the first nondivisor of 2n itself. -/
theorem discrepancy_limit_full {α : Type*} {F : Filter α} (n : α → ℕ)
    (h : Tendsto (fun x => firstMissing (2 * n x)) F atTop) :
    Tendsto (fun x => (f (2 * n x) : ℝ) * Real.log (Real.log (firstMissing (2 * n x))) /
      Real.log (firstMissing (2 * n x))) F (𝓝 2) := by
  rw [missing_bridge] at h
  rw [f_bridge, missing_bridge]
  exact BinaryDiscrepancy.discrepancy_limit_full n h

end UniformDiscrepancy
