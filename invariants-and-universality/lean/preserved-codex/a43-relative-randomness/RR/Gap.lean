import RR.Variance
open Filter RR.Generators
open scoped Topology
open Finset MeasureTheory
open scoped Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.UltrafilterRepresentation (wordExtension)
open InvariantsUniversality.InvariantChoice.FiniteHead
namespace RR.Fourier
noncomputable section


def avg {I X : Type} [Fintype I] (T : I → X → X) (f : X → ℝ) (x : X) :=
  (∑ i, f (T i x)) / Fintype.card I
def mean (f : Tape → ℝ) := ∫ x, f x ∂fairHaar
def energyAt (f : Tape → ℝ) (a : ℝ) := ∫ x, (f x - a)^2 ∂fairHaar
def Gap {I : Type} [Fintype I] (T : I → Tape → Tape) (f : Tape → ℝ) :=
  energyAt (avg T f) (mean f) ≤ 4 / (Fintype.card I : ℝ) * energyAt f (mean f)
def FiniteRead (n : ℕ) (f : Tape → ℝ) :=
  ∀ x y : Tape, (∀ i < n, x i = y i) → f x = f y

def coefficient (n : ℕ) (f : Tape → ℝ) (A : Finset ℕ) :=
  ∑ w : Fin n → Bool, (f (wordExtension w) / 2^n) * char A (wordExtension w)

theorem expand_value {n : ℕ} {f : Tape → ℝ} (h : FiniteRead n f) (x : Tape) :
    poly (range n).powerset id (coefficient n f) x = f x := by
  let a := fun i : Fin n => x i
  have e (w : Fin n → Bool) : (∀ i < n, wordExtension w i = x i) ↔ w = a := by
    constructor
    · intro l
      funext i
      simpa [wordExtension,i.isLt] using l i i.isLt
    rintro rfl i hi
    simp [a,wordExtension,hi]
  simp only [poly,id_eq,coefficient,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,kernel,e,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rw [div_mul_cancel₀ _ (by positivity)]
  exact h _ _ ((e a).mpr rfl)

theorem center_value {n : ℕ} {f : Tape → ℝ} (h : FiniteRead n f) :
    ∃ (D : Finset (Finset ℕ)) (c : Finset ℕ → ℝ), (∀ A ∈ D, A.Nonempty) ∧
      ∀ x, f x - mean f = poly D id c x := by
  let W := (range n).powerset
  have a : (∅ : Finset ℕ) ∈ W := by simp [W]
  have p : mean f = coefficient n f ∅ := by
    unfold mean
    simp_rw [← expand_value h]
    unfold poly
    rw [integral_finsetSum (f:=fun i x => coefficient n f i * char (id i) x) (range n).powerset (fun i _ => integr (continuous_const.mul (cont (id i)))),
      sum_eq_single_of_mem ∅ a]
    · simp [char]
    intro j _ l
    have u := orth (A:=j) (B:=∅) l
    have v : (∫ x, char j x ∂fairHaar) = 0 := by simpa [char] using u
    rw [id_eq,integral_const_mul,v,mul_zero]
  refine ⟨W.erase ∅,coefficient n f,fun A t => nonempty_iff_ne_empty.mpr (mem_erase.mp t).1,fun x => ?_⟩
  rw [← expand_value h,p]
  unfold poly
  rw [sum_erase_eq_sub a]
  simp [char,W]

theorem finite_gap {n : ℕ} (side : Bool) (u : 0 < Fintype.card (Letter n))
    {k : ℕ} {f : Tape → ℝ} (h : FiniteRead k f) : Gap (@action n side) f := by
  obtain ⟨D,c,z,y⟩ := center_value h
  have v := spectral side D c n z
  let d : ℝ := Fintype.card (Letter n)
  have l : 0 < d := by unfold d; exact_mod_cast u
  have e (x : Tape) : (∑ s : Letter n, poly D id c (action side s x))^2 =
      d^2 * (avg (@action n side) f x - mean f)^2 := by
    simp_rw [← y]
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_pow]
    unfold avg
    change (_ - d * _)^2 = (d * (_ / d - _))^2
    rw [mul_sub,mul_div_cancel₀ _ l.ne']
  simp_rw [e] at v
  rw [integral_const_mul] at v
  unfold Gap energyAt
  simp_rw [y]
  rw [parseval _ _ _ Function.injective_id.injOn]
  apply (mul_le_mul_iff_right₀ (pow_pos l 2)).mp
  refine v.trans ?_
  change 4*d*_ ≤ d^2 * (4/d*_)
  field_simp
  exact le_rfl

variable {I : Type} [Fintype I] {T : I → Tape → Tape}
variable {M : ℝ}

def Bound (M : ℝ) (f : Tape → ℝ) := Measurable f ∧ ∀ x, 0 ≤ f x ∧ f x ≤ M
theorem Bound.average {f} (h : Bound M f) (t : ∀ i, MeasurePreserving (T i) fairHaar fairHaar)
    (u : 0 < Fintype.card I) : Bound M (avg T f) := by
  refine ⟨(Finset.measurable_sum _ fun i _ => h.1.comp (t i).measurable).div_const _,fun x => ?_⟩
  have d : (0:ℝ) < Fintype.card I := by exact_mod_cast u
  exact ⟨div_nonneg (sum_nonneg fun _ _ => (h.2 _).1) d.le,
    (div_le_iff₀ d).mpr ((sum_le_sum (fun i _ => (h.2 (T i x)).2)).trans
      (by simp [mul_comm]))⟩
theorem Bound.int {f} (h : Bound M f) : Integrable f fairHaar := by
  apply (integrable_const M).mono' h.1.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (h.2 _).1]
  exact (h.2 _).2
theorem Bound.bounds {f} (h : Bound M f) : 0 ≤ mean f ∧ mean f ≤ M :=
  ⟨integral_nonneg fun _ => (h.2 _).1,
    (integral_mono h.int (integrable_const M) (fun _ => (h.2 _).2)).trans (by simp)⟩
theorem Bound.centered {f a} (h : Bound M f) (p : 0 ≤ a ∧ a ≤ M) :
    Bound (M^2) (fun x => (f x - a)^2) := by
  refine ⟨(h.1.sub measurable_const).pow_const 2,fun x => ⟨sq_nonneg _,?_⟩⟩
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (p.1.trans p.2)]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ p.1).trans (h.2 _).2,
    (sub_le_self _ (h.2 _).1).trans p.2⟩

theorem mean_limit {F : ℕ → Tape → ℝ} {f : Tape → ℝ}
    (b : ∀ i, Bound M (F i)) (e : ∀ᵐ x ∂fairHaar, Tendsto (fun i => F i x) atTop (𝓝 (f x))) :
    Tendsto (fun i => mean (F i)) atTop (𝓝 (mean f)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun i => (b i).1.aestronglyMeasurable) (integrable_const M) _ e
  intro i
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg ((b i).2 _).1]
  exact ((b i).2 _).2

theorem gap_limit (t : ∀ i, MeasurePreserving (T i) fairHaar fairHaar)
    (u : 0 < Fintype.card I) {F : ℕ → Tape → ℝ} {f : Tape → ℝ}
    (b : ∀ i, Bound M (F i)) (e : ∀ᵐ x ∂fairHaar, Tendsto (fun i => F i x) atTop (𝓝 (f x)))
    (h : ∀ i, Gap T (F i)) : Gap T f := by
  have a := mean_limit b e
  have r : ∀ᵐ x ∂fairHaar, ∀ j, Tendsto (fun i => F i (T j x)) atTop (𝓝 (f (T j x))) := by
    apply ae_all_iff.mpr
    intro j
    have q := (t j).quasiMeasurePreserving.ae e
    exact q
  have v : Tendsto (fun i => energyAt (avg T (F i)) (mean (F i))) atTop
      (𝓝 (energyAt (avg T f) (mean f))) := by
    apply mean_limit (f:=fun x => (avg T f x - mean f)^2) (fun i => ((b i).average t u).centered (b i).bounds)
    filter_upwards [r] with x m
    exact (((tendsto_finsetSum Finset.univ fun j _ => m j).div_const _).sub a).pow 2
  have w : Tendsto (fun i => energyAt (F i) (mean (F i))) atTop (𝓝 (energyAt f (mean f))) := by
    apply mean_limit (f:=fun x => (f x - mean f)^2) (fun i => (b i).centered (b i).bounds)
    filter_upwards [e] with x m
    exact (m.sub a).pow 2
  exact le_of_tendsto_of_tendsto v (w.const_mul _) (Eventually.of_forall h)
end
end RR.Fourier
