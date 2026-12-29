import RR.Generators
open MeasureTheory Finset
open scoped Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor rawXor_translate_cont)
open InvariantsUniversality.InvariantChoice.FiniteHead (PrefixDetermined)
namespace RR.Fourier
noncomputable section

def bit (x : Tape) (i : ℕ) : ℝ := if x i then -1 else 1
def char (A : Finset ℕ) (x : Tape) : ℝ := ∏ i ∈ A, bit x i

theorem integr {f : Tape → ℝ} (h : Continuous f) : Integrable f fairHaar :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem cont (A : Finset ℕ) : Continuous (char A) := by
  apply continuous_finsetProd
  intro i _
  exact (continuous_of_discreteTopology (f:=fun b : Bool => if b then (-1:ℝ) else 1)).comp
    (continuous_apply i)

theorem sq (A : Finset ℕ) (x : Tape) : char A x * char A x = 1 := by
  rw [char,← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  unfold bit
  split <;> norm_num

def flip (k : ℕ) := rawXor (fun i => decide (i=k))
theorem flip_eq (k : ℕ) (A : Finset ℕ) (x : Tape) :
    char A (flip k x) = if k ∈ A then -char A x else char A x := by
  have u (B : Finset ℕ) (h : k ∉ B) : char B (flip k x) = char B x := by
    apply prod_congr rfl
    intro i hi
    simp [bit,flip,rawXor,show i ≠ k from fun e => h (e ▸ hi)]
  by_cases a : k ∈ A
  · rw [ite_eq_left a]
    conv_lhs => rw [← insert_erase a]
    conv_rhs => rw [← insert_erase a]
    simp only [char,prod_insert (notMem_erase _ _)]
    have e := u (A.erase k) (notMem_erase _ _)
    unfold char at e
    rw [e]
    cases h : x k <;> simp [bit,flip,rawXor,h]
  rw [ite_eq_right a,u _ a]

theorem orth_left (A B : Finset ℕ) {k : ℕ} (a : k ∈ A) (b : k ∉ B) :
    (∫ x, char A x * char B x ∂fairHaar) = 0 := by
  have m : Measurable (flip k) := (rawXor_translate_cont _).measurable
  have t : fairHaar.map (flip k) = fairHaar := InvariantsUniversality.JPCube.fairHaar_translate _
  have e := integral_map (μ:=fairHaar) m.aemeasurable
    ((cont A).mul (cont B)).aestronglyMeasurable
  rw [t] at e
  simp only [Pi.mul_apply,flip_eq,a,b,ite_true,ite_false,neg_mul,integral_neg] at e
  linarith

theorem orth {A B : Finset ℕ} (h : A ≠ B) :
    (∫ x, char A x * char B x ∂fairHaar) = 0 := by
  by_cases a : A ⊆ B
  · have t : ¬ B ⊆ A := fun q => h (Subset.antisymm a q)
    obtain ⟨i,u,v⟩ := Finset.not_subset.mp t
    simp_rw [mul_comm (char A _)]
    exact orth_left _ _ u v
  obtain ⟨i,u,v⟩ := Finset.not_subset.mp a
  exact orth_left _ _ u v

variable {J : Type}
def poly (D : Finset J) (A : J → Finset ℕ) (c : J → ℝ) (x : Tape) :=
  ∑ j ∈ D, c j * char (A j) x

theorem poly_cont (D : Finset J) (A : J → Finset ℕ) (c : J → ℝ) :
    Continuous (poly D A c) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (cont _)

theorem parseval (D : Finset J) (A : J → Finset ℕ) (c : J → ℝ)
    (h : Set.InjOn A D) :
    (∫ x, (poly D A c x)^2 ∂fairHaar) = ∑ j ∈ D, c j ^ 2 := by
  have a (i j : J) : Continuous (fun x => c i * char (A i) x * (c j * char (A j) x)) :=
    (continuous_const.mul (cont _)).mul (continuous_const.mul (cont _))
  simp only [poly,pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum D (fun i _ => integr (continuous_finsetSum D fun j _ => a j i))]
  apply sum_congr rfl
  intro i u
  rw [integral_finsetSum D (fun j _ => integr (a j i)),sum_eq_single_of_mem i u]
  · simp only [mul_mul_mul_comm (c i) _ (c i),sq,mul_one,integral_const,probReal_univ,one_smul]
  intro j v l
  have e : A j ≠ A i := fun g => l (h v u g)
  simp only [mul_mul_mul_comm (c j) _ (c i),integral_const_mul,orth e,mul_zero]

end
end RR.Fourier
