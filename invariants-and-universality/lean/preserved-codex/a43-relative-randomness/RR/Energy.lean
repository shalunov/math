import RR.Gap
open Finset MeasureTheory Filter RR.Generators
open scoped Classical Topology
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
namespace RR.Fourier
noncomputable section
variable {I : Type} [Fintype I] {T : I → Tape → Tape} {f : Tape → ℝ} {M : ℝ}

def second (f : Tape → ℝ) := ∫ x, (f x)^2 ∂fairHaar

theorem Bound.sq (h : Bound M f) : Bound (M^2) (fun x => (f x)^2) :=
  ⟨h.1.pow_const 2,fun _ => ⟨sq_nonneg _,pow_le_pow_left₀ (h.2 _).1 (h.2 _).2 _⟩⟩

theorem variance_id (h : Bound M f) :
    energyAt f (mean f) + (mean f)^2 = second f := by
  have l (x : Tape) : (f x - mean f)^2 = (f x)^2 - (2*mean f) * f x + (mean f)^2 := by ring
  unfold energyAt second
  simp_rw [l]
  have k : Integrable (fun x => (f x)^2 - (2*mean f) * f x) fairHaar := h.sq.int.sub (h.int.const_mul _)
  rw [integral_add k (integrable_const _),
    integral_sub h.sq.int (h.int.const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul]
  unfold mean
  ring

theorem var_le (h : Bound M f) : energyAt f (mean f) ≤ second f :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (variance_id h).le

theorem average_mean (h : Bound M f) (t : ∀ i, MeasurePreserving (T i) fairHaar fairHaar)
    (u : 0 < Fintype.card I) : mean (avg T f) = mean f := by
  have e (i : I) : (∫ x, f (T i x) ∂fairHaar) = mean f := by
    rw [← integral_map (t i).measurable.aemeasurable h.1.aestronglyMeasurable,(t i).map_eq]
    rfl
  unfold mean avg
  have b (i : I) : Bound M (fun x => f (T i x)) := ⟨h.1.comp (t i).measurable,fun _ => h.2 _⟩
  rw [integral_div,integral_finsetSum _ (fun i _ => (b i).int)]
  simp_rw [e]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by exact_mod_cast u.ne')]
  rfl

theorem small_mean (h : Bound M f) {B : Set Tape} (b : MeasurableSet B)
    (s : fairHaar.real B ≤ 1/256) (z : ∀ x, x ∉ B → f x = 0) :
    256 * (mean f)^2 ≤ second f := by
  let c := 256*mean f
  have v : (∫ x, (2*c)*f x - B.indicator (fun _ => c^2) x ∂fairHaar) ≤ second f := by
    apply integral_mono ((h.int.const_mul _).sub ((integrable_const _).indicator b)) h.sq.int
    intro x
    change (2*c) * f x - B.indicator (fun _ => c^2) x ≤ (f x)^2
    by_cases a : x ∈ B
    · rw [Set.indicator_of_mem a]
      nlinarith [sq_nonneg (f x-c)]
    simp [Set.indicator_of_notMem a,z x a]
  rw [integral_sub (h.int.const_mul _) ((integrable_const _).indicator b),
    integral_const_mul,integral_indicator b,setIntegral_const,smul_eq_mul] at v
  change 2*c*mean f - fairHaar.real B * c^2 ≤ _ at v
  have d := mul_le_mul_of_nonneg_right s (sq_nonneg c)
  unfold c at v d
  linarith

variable {X : Type}
def iterate (R : I → X → X) (g : X → ℝ) : ℕ → X → ℝ
  | 0 => g
  | n+1 => avg R (iterate R g n)

theorem Bound.iterates (h : Bound M f) (t : ∀ i, MeasurePreserving (T i) fairHaar fairHaar)
    (u : 0 < Fintype.card I) (n : ℕ) : Bound M (iterate T f n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.average t u

theorem iterate_mean (h : Bound M f) (t : ∀ i, MeasurePreserving (T i) fairHaar fairHaar)
    (u : 0 < Fintype.card I) (n : ℕ) : mean (iterate T f n) = mean f := by
  induction n with
  | zero => rfl
  | succ n ih => exact (average_mean (h.iterates t u n) t u).trans ih

def Expands (T : I → Tape → Tape) :=
  ∀ {M : ℕ} {f : Tape → ℝ}, Bound M f → energyAt (avg T f) (mean f) ≤
    (1/65536)*energyAt f (mean f)

theorem mix {M : ℕ} (h : Bound M f) (t : ∀ i, MeasurePreserving (T i) fairHaar fairHaar)
    (u : 0 < Fintype.card I) (l : Expands T) (n : ℕ) :
    energyAt (iterate T f n) (mean f) ≤ (1/16)^n * energyAt f (mean f) := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    have q := l (h.iterates t u n)
    rw [iterate_mean h t u] at q
    rw [iterate,pow_succ]
    have a : 0 ≤ energyAt (iterate T f n) (mean f) := integral_nonneg fun _ => sq_nonneg _
    linarith

theorem decrease {M : ℕ} (h : Bound M f) (t : ∀ i, MeasurePreserving (T i) fairHaar fairHaar)
    (u : 0 < Fintype.card I) (l : Expands T) (n : ℕ) :
    second (iterate T f n) ≤ second f := by
  rw [← variance_id (h.iterates t u n),iterate_mean h t u,← variance_id h]
  exact add_le_add_left ((mix h t u l n).trans (mul_le_of_le_one_left
    (integral_nonneg fun _ => sq_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num)))) _
end
end RR.Fourier
