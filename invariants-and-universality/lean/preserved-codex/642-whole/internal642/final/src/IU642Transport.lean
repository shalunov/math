import IU642Internal
import IU642TernaryComponents

/-!
Finite comparison with the original harmonic carrier. No identification of
the model's omega with external naturals, or of its reals with all streams,
is made. The boundedness equivalence below quantifies only over the explicitly
displayed standard indices and standard integer bounds.
-/

open InvariantsUniversality.Chapter4.HighTargets
open InvariantsUniversality.Chapter6
namespace IU823FO.CM642
noncomputable section
universe u
variable {M : Model.{u}}
open Classical

def std (M : Model.{u}) : ℕ → N M
  | 0 => 0
  | n+1 => S (std M n)

theorem std_plus (M : Model.{u}) (n k : ℕ) :
    plus (std M n) (std M k) = std M (n+k) := by
  induction k with
  | zero => exact p0 _
  | succ k ih => rw [show std M (k+1) = S (std M k) from rfl,ps,ih,Nat.add_succ,std]

theorem std_mul (M : Model.{u}) (n k : ℕ) :
    mul (std M n) (std M k) = std M (n*k) := by
  induction k with
  | zero => rw [Nat.mul_zero,std,mul0]
  | succ k ih => rw [show std M (k+1) = S (std M k) from rfl,mulS,ih,std_plus,Nat.mul_succ]

theorem std_fac (M : Model.{u}) (n : ℕ) : fac (std M n) = std M n.factorial := by
  have u : Step (M:=M) (fun i z => mul z (S i)) := fun a b => dmul b a.s
  induction n with
  | zero => exact iter_zero _ u
  | succ n ih =>
    have e : fac (std M (n+1)) = mul (fac (std M n)) (std M (n+1)) := iter_succ _ u _
    rw [e,ih,std_mul,Nat.factorial_succ,Nat.mul_comm]

theorem std_lt {n k : ℕ} : std M n < std M k ↔ n < k := by
  induction k generalizing n with
  | zero => exact iff_of_false (lt0 _) (Nat.not_lt_zero _)
  | succ k ih =>
    cases n with
    | zero => exact iff_of_true (ltS.mpr (zle _)) (Nat.succ_pos _)
    | succ n => exact ss.trans ((ih (n:=n)).trans Nat.succ_lt_succ_iff.symm)

theorem std_le {n k : ℕ} : std M n ≤ std M k ↔ n ≤ k :=
  ltS.symm.trans ((std_lt (M:=M) (n:=n) (k:=k+1)).trans Nat.lt_succ_iff)

def ordinary (a : Real M) : CM202.C := fun n => decide (M.mem (std M n).v a.v)
theorem bit_eq (a b : Real M) (n : ℕ) :
    bit a (std M n) = bit b (std M n) ↔ ordinary a n = ordinary b n := by
  unfold ordinary bit
  by_cases p : M.mem (std M n).v a.v <;> by_cases q : M.mem (std M n).v b.v <;>
    simp [p,q,nz,Ne.symm nz]

def nativeSum (x y : CM202.C) : ℕ → ℕ
  | 0 => 0
  | n+1 => nativeSum x y n * (n+1) + if x n = y n then 0 else n.factorial

theorem std_num (a b : Real M) (n : ℕ) :
    num a b (std M n) = std M (nativeSum (ordinary a) (ordinary b) n) := by
  induction n with
  | zero => exact num0 _ _
  | succ n ih =>
    have e : delta a b (std M n) =
        std M (if ordinary a n = ordinary b n then 0 else n.factorial) := by
      unfold delta
      by_cases p : ordinary a n = ordinary b n
      · rw [ite_eq_left p,ite_eq_left ((bit_eq a b n).mpr p)]; rfl
      rw [ite_eq_right p,ite_eq_right (mt (bit_eq a b n).mp p),std_fac]
    rw [show std M (n+1) = S (std M n) from rfl,numS,ih,e,nativeSum,← std_plus,← std_mul]
    rfl

theorem native_exact (x y : CM202.C) (n : ℕ) :
    (nativeSum x y n : ℝ) = (n.factorial : ℝ) * CM202.band x y 0 n := by
  induction n with
  | zero => simp [nativeSum,CM202.band]
  | succ n ih =>
    rw [nativeSum,Nat.factorial_succ,CM202.band_zero,Finset.sum_range_succ,← CM202.band_zero]
    by_cases e : x n = y n
    · simp only [e,ite_true,CM202.toll,ne_eq,not_true_eq_false,ite_false,add_zero]
      push_cast
      rw [ih]; ring
    · rw [ite_eq_right e,CM202.toll,ite_eq_left e,CM202.wt]
      push_cast
      rw [ih]
      field_simp

theorem native_le (x y : CM202.C) (n K : ℕ) :
    nativeSum x y n ≤ K * n.factorial ↔ CM202.band x y 0 n ≤ (K : ℝ) := by
  have p : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [← Nat.cast_le (α:=ℝ),native_exact,Nat.cast_mul,mul_comm (K : ℝ)]
  exact mul_le_mul_iff_right₀ p

theorem finite_match (a b : Real M) (n K : ℕ) :
    num a b (std M n) ≤ mul (std M K) (fac (std M n)) ↔
      CM202.band (ordinary a) (ordinary b) 0 n ≤ (K : ℝ) := by
  rw [std_num,std_fac,std_mul,std_le,native_le]

def OrdinaryBound (x y : CM202.C) := ∃ K, ∀ n, nativeSum x y n ≤ K * n.factorial

theorem ordinary_iff (x y : CM202.C) : OrdinaryBound x y ↔ harmonic.r x y := by
  rw [CM202.harm_bounded]
  constructor
  · rintro ⟨K,h⟩; exact ⟨K,fun n => (native_le x y n K).mp (h n)⟩
  · rintro ⟨r,h⟩
    obtain ⟨K,hK⟩ := exists_nat_gt r
    exact ⟨K,fun n => (native_le x y n K).mpr ((h n).trans hK.le)⟩

theorem standard_bounds (a b : Real M) :
    (∃ K : ℕ, ∀ n : ℕ, num a b (std M n) ≤ mul (std M K) (fac (std M n))) ↔
      harmonic.r (ordinary a) (ordinary b) := by
  simp only [std_num,std_fac,std_mul,std_le]
  exact ordinary_iff _ _

theorem ordinary_failure_test {U : ℕ → Set CM202.C} {f : CM202.C → CM202.C}
    (ho : ∀ i, IsOpen (U i)) (cu : ContinuousOn f (⋂ i, U i)) :
    (∀ x ∈ ⋂ i, U i, ∀ y ∈ ⋂ i, U i, OrdinaryBound x y ↔ OrdinaryBound (f x) (f y)) ↔
      (∀ K, WellFounded (CM202.Test.descent (CM202.Test.table U id f) K)) ∧
      (∀ K, WellFounded (CM202.Test.descent (CM202.Test.table U f id) K)) := by
  simp only [ordinary_iff]
  exact CM202.Test.reduction_iff ho cu

theorem native_zero (x y : CM202.C) (n : ℕ) :
    nativeSum x y n = 0 ↔ CM202.key n x = CM202.key n y := by
  constructor
  · intro h
    have b : CM202.band x y 0 n ≤ 0 := by
      simpa using (native_le x y n 0).mp (by simp [h])
    rw [CM202.band_zero] at b
    funext i
    change x i.val = y i.val
    by_contra e
    have p : CM202.toll x y i.val ≤ 0 :=
      (Finset.single_le_sum (fun j _ => CM202.toll_nn x y j)
        (Finset.mem_range.mpr i.isLt)).trans b
    rw [CM202.toll,ite_eq_left e] at p
    exact (not_lt.mpr p) (CM202.wt_pos _)
  · intro e
    have h : CM202.Same n x y := fun i hi => congrFun e ⟨i,hi⟩
    have z := (native_le x y n 0).mpr (by
      rw [CM202.band_same h (v:=y) (fun _ _ => rfl)]
      simp [CM202.band,CM202.toll])
    simpa using z

theorem ordinary_compact_test {m : ℕ → ℕ} {g : CM202.C → CM202.C}
    (h : CM202.Blocks m g) {K : Set CM202.C} (hk : IsClosed K) :
    Set.range g ⊆ K ↔ ∀ n (s : Fin n → Bool), ∃ y ∈ K,
      nativeSum y (g (CM202.fill n s)) (m n) = 0 := by
  simp only [native_zero]
  exact h.test_range hk

theorem ordinary_block_test {m : ℕ → ℕ} {g : CM202.C → CM202.C}
    (h : CM202.Blocks m g) (n : ℕ) (s t : Fin (n+1) → Bool) :
    let x := CM202.fill _ (CM202.wordTree m g (n+1) s)
    let y := CM202.fill _ (CM202.wordTree m g (n+1) t)
    |(nativeSum x y (m (n+1)) : ℝ) / ((m (n+1)).factorial : ℝ) -
      (nativeSum x y (m n) : ℝ) / ((m n).factorial : ℝ) -
      (if s (Fin.last n) ≠ t (Fin.last n) then CM202.wt n else 0)| < CM202.err n / 2 := by
  intro x y
  have eq (k : ℕ) : (nativeSum x y k : ℝ) / (k.factorial : ℝ) = CM202.band x y 0 k := by
    have p : (0:ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [native_exact,mul_comm,mul_div_cancel_right₀ _ p.ne']
  rw [eq,eq,← CM202.band_split x y (h.inc.monotone (Nat.le_succ n)),add_sub_cancel_left]
  exact h.test_dist n s t

end
end IU823FO.CM642
