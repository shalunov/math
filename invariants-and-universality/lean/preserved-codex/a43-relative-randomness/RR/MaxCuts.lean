import RR.BumpCuts
open MeasureTheory Set RR.Cube RR.Enum RR.Transport
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open scoped Classical
namespace RR.Laws
noncomputable section

def batch (μ : ℕ → Law) : ℕ → List (Measure Point)
  | 0 => []
  | n+1 => (μ n : Measure Point) :: batch μ n

theorem batch_spec (μ : ℕ → Law) (n : ℕ) (ν : Measure Point) :
    ν ∈ batch μ n ↔ ∃ i < n, ν = (μ i : Measure Point) := by
  induction n with
  | zero => simp [batch]
  | succ n ih =>
    rw [batch,List.mem_cons,ih]
    constructor
    · rintro (a|⟨i,l,e⟩)
      · exact ⟨n,n.lt_succ_self,a⟩
      exact ⟨i,l.trans n.lt_succ_self,e⟩
    rintro ⟨i,l,e⟩
    rcases (Nat.lt_succ_iff.mp l).eq_or_lt with rfl|u
    · exact .inl e
    exact .inr ⟨i,u,e⟩

theorem guard_max (k : ℕ) (x y : ℝ) :
    guardMass k (max x y) ↔
      if side k = 0 then guardMass k x ∨ guardMass k y else guardMass k x ∧ guardMass k y := by
  unfold guardMass
  rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _),max_add]
  split <;> simp [lt_max_iff,max_lt_iff]

theorem guard_high (μ : ℕ → Law) (z : Point) (k n : ℕ) :
    guardMass k (high z (ii k) (batch μ n)) ↔
      (side k = 0 ∧ (uu k < vv k ∨ ∃ i < n, guardMass k (bumpMass (μ i) z (ii k)))) ∨
      (side k ≠ 0 ∧ vv k < uu k ∧ ∀ i < n, guardMass k (bumpMass (μ i) z (ii k))) := by
  induction n with
  | zero =>
    by_cases h : side k = 0 <;> simp [batch,high,guardMass,h]
  | succ n ih =>
    rw [batch,high,guard_max,ih]
    change (if side k = 0 then guardMass k (bumpMass (μ n) z (ii k)) ∨ _ else
      guardMass k (bumpMass (μ n) z (ii k)) ∧ _) ↔ _
    by_cases h : side k = 0
    · simp only [h,ite_true,true_and,ne_eq,not_true_eq_false,false_and,or_false, Nat.exists_lt_succ_right]
      exact (or_comm.trans or_assoc)
    simp only [h,ite_false,false_and,ne_eq,not_false_eq_true,true_and,false_or,Nat.forall_lt_succ_right]
    exact (and_comm.trans and_assoc)

def maxRead (X : Record) (t : ℕ) :=
  let k := t.unpair.2
  let n := t.unpair.1
  (side k = 0 ∧ (uu k < vv k ∨ ∃ i < n, Nat.pair i k ∈ X)) ∨
    (side k ≠ 0 ∧ vv k < uu k ∧ ∀ i < n, Nat.pair i k ∈ X)

theorem max_test : Test maxRead := by
  have a : Num (fun t => uu t.unpair.2) := fun _ => projL (projR (projR .right))
  have b : Num (fun t => vv t.unpair.2) := fun _ => projL (projR (projR (projR .right)))
  have c : Dec (fun k => side k.unpair.2 = 0) := fun _ =>
    Check.eq (projR (projR (projR (projR .right)))) (.const 0)
  unfold maxRead
  apply Test.or
  · apply Test.and (test_check c)
    apply Test.or (test_check fun O => Check.lt (a O) (b O))
    apply test_ex
    exact (test_check fun _ => Check.lt .right (projL .left)).and
      (test_mem fun _ => .pair .right (projR .left))
  apply Test.and (test_check fun O => (c O).not)
  apply Test.and (test_check fun O => Check.lt (b O) (a O))
  apply test_all (fun _ => .left)
  exact test_mem fun _ => .pair .right (projR .left)

def maxima (μ : ℕ → Law) (z : Point) : Record :=
  {t | t.unpair.2 ∈ realCuts (fun j => high z j (batch μ t.unpair.1))}
theorem max_cuts (μ : ℕ → Law) (z : Point) : Reduces (maxima μ z) (massCuts μ z) := by
  refine ⟨_,max_test,?_⟩
  ext t
  simp only [Set.mem_ofPred_eq,maxima,maxRead,massCuts,Nat.unpair_pair,real_guard,guard_high]
end
end RR.Laws
