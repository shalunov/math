module

public import Paper3.Labels
@[expose] public section

noncomputable section
open Finset MeasureTheory
namespace Paper3.Labels
variable {n : ℕ} {ι : Type} [Fintype ι]

def dec (d : Profile n) (i : Fin n) : Profile n := fun j => if j = i then d j - 1 else d j
def inc (d : Profile n) (i : Fin n) : Profile n := fun j => if j = i then d j + 1 else d j
def factorials (d : Profile n) : ℝ := ∏ i, (Nat.factorial (d i):ℝ)
theorem factorials_pos (d : Profile n) : 0 < factorials d :=
  prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
theorem dec_inc (d : Profile n) (i : Fin n) : dec (inc d i) i = d := by
  funext j; by_cases h : j = i <;> simp [inc,dec,h]
theorem inc_dec (d : Profile n) (i : Fin n) (h : d i ≠ 0) : inc (dec d i) i = d := by
  funext j; by_cases he : j = i
  · subst j; simp [inc,dec,Nat.sub_add_cancel (show 1 ≤ d i by omega)]
  · simp [inc,dec,he]
theorem factorials_inc (d : Profile n) (i : Fin n) :
    factorials (inc d i) = (inc d i i:ℝ) * factorials d := by
  unfold factorials
  rw [← mul_prod_erase univ _ (mem_univ i),← mul_prod_erase univ
    (fun j => (Nat.factorial (d j):ℝ)) (mem_univ i), ← mul_assoc]
  congr 1
  · simp [inc,Nat.factorial_succ]
  · apply prod_congr rfl
    intro j hj
    simp [inc,(mem_erase.mp hj).1]

theorem multiplicity_dec [LinearOrder ι] (c : ι → Fin n) (a : ι) :
    multiplicity (fewer a c) = dec (multiplicity c) (c a) := by
  funext i
  rw [dec,multiplicity_remove c a]
  by_cases h : c a = i
  · subst i; simp
  · simp [h,Ne.symm h]

theorem sum_multiplicity (c : ι → Fin n) : ∑ i, multiplicity c i = Fintype.card ι := by
  unfold multiplicity
  rw [sum_comm]; simp

theorem group_slots (c : ι → Fin n) (F : Fin n → ℝ) :
    ∑ a, F (c a) = ∑ i, (multiplicity c i:ℝ) * F i := by
  simp only [multiplicity,Nat.cast_sum,sum_mul]
  rw [sum_comm (s:= (univ : Finset (Fin n)))]
  simp

def convolve (b : ℝ) (f : ℝ → ℝ) (L : ℝ) :=
  ∫ s in (0:ℝ)..L, Real.exp ((L-s)*b) * f s
theorem convolve_cont (b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (convolve b f) := by
  let g := fun s => Real.exp (-s*b) * f s
  have hg : Continuous g := by unfold g; fun_prop
  have hu : Continuous (fun t => ∫ s in (0:ℝ)..t, g s) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).continuousAt
  have he : convolve b f = fun t => Real.exp (t*b) * ∫ s in (0:ℝ)..t, g s := by
    funext t
    rw [convolve,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp [g]; rw [← mul_assoc,← Real.exp_add]; ring_nf
  rw [he]; exact Continuous.mul (by fun_prop) hu

def walk (V : Spin n → ℝ) (y : Spin n) : ℕ → Profile n → KernelCol n
  | 0, _, x, L => if y=x then Real.exp (L*V x) else 0
  | k+1, d, x, L => ∑ i, if d i = 0 then 0 else
      convolve (V x) (walk V y k (dec d i) (flip i x)) L

theorem walk_cont (V : Spin n → ℝ) (y : Spin n) (k : ℕ) (d : Profile n) (x : Spin n) :
    Continuous (walk V y k d x) := by
  induction k generalizing d x with
  | zero =>
    change Continuous (fun L => walk V y 0 d x L)
    by_cases h : y = x <;> simp only [walk,h,if_true,if_false] <;> fun_prop
  | succ k ih =>
    change Continuous (fun L => walk V y (k+1) d x L)
    simp only [walk]
    apply continuous_finsetSum
    intro i _
    by_cases h : d i = 0
    · simp only [if_pos h]; exact continuous_const
    · simp only [if_neg h]; exact convolve_cont _ (ih _ _)
end Paper3.Labels
