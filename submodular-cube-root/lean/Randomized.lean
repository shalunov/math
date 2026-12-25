import Rates
import Mathlib.MeasureTheory.Integral.Average

/-!
Section 13, learning. A randomized rule may assign an arbitrary probability
measure on real-valued hypotheses to each possible labeled tuple. For a fixed
tuple of inputs, condition on each possible tuple of labels. One deterministic
choice per labeled tuple incurs at most the average number of failures over
the compatible rank patterns. This allows the finite counting argument to
be used without any assumption of finite support for the learner's coins.
-/
noncomputable section
open Finset MeasureTheory Cube.Labels
open scoped Classical
namespace CubeRoot

private theorem randomize {J U Y : Type} [Fintype J] [MeasurableSpace Y]
    (u : J → U) (μ : U → Measure Y) (hμ : ∀ w, IsProbabilityMeasure (μ w))
    (E : J → Set Y) (hE : ∀ j, MeasurableSet (E j)) {c : ℝ}
    (h : ∀ run : U → Y, c ≤ ∑ j, Cube.Stat.bit (run (u j) ∈ E j)) :
    c ≤ ∑ j, (μ (u j) (E j)).toReal := by
  let fiber (w) := univ.filter fun j => u j = w
  have pick (w) : ∃ y, (∑ j ∈ fiber w, Cube.Stat.bit (y ∈ E j)) ≤
      ∑ j ∈ fiber w, (μ (u j) (E j)).toReal := by
    let _ := hμ w
    let v (j : J) := (E j).indicator (1 : Y → ℝ)
    have hv (j) (_ : j ∈ fiber w) : Integrable (v j) (μ w) :=
      (integrable_const (μ := μ w) (1 : ℝ)).indicator (hE j)
    obtain ⟨y, hy⟩ := exists_le_integral (integrable_finsetSum (fiber w) hv)
    rw [integral_finsetSum (fiber w) hv] at hy
    refine ⟨y, ?_⟩
    calc
      _ = ∑ j ∈ fiber w, v j y := by
        simp only [v, Cube.Stat.bit, Set.indicator_apply, Pi.one_apply]
      _ ≤ _ := hy
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        rw [(mem_filter.mp hj).2]
        exact integral_indicator_one (hE j)
  choose run hr using pick
  have maps : ∀ j ∈ univ, u j ∈ univ.image u := fun j hj => mem_image_of_mem u hj
  apply (h run).trans
  rw [← sum_fiberwise_of_maps_to maps, ← sum_fiberwise_of_maps_to maps
    (fun j => (μ (u j) (E j)).toReal)]
  refine sum_le_sum fun w _ => ?_
  apply le_trans _ (hr w)
  exact le_of_eq (sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2])

variable {n : ℕ}

theorem measurable_failure (D : Law n) (f : X n → ℝ) (a : ℝ) :
    MeasurableSet {g | 1 / 4 < errorMass D f g a} := by
  apply measurableSet_lt measurable_const
  unfold errorMass prob
  apply Finset.measurable_fun_sum
  intro S _
  apply Measurable.ite _ measurable_const measurable_const
  have hm : Measurable (fun g : X n → ℝ => g S) := measurable_pi_apply S
  exact ((measurableSet_le hm (measurable_const (a := f S))).inter
    (measurableSet_le (measurable_const (a := f S)) (hm.const_mul a))).compl

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → X n}

/-- Uniform test and sampling law on the distinct prescribed blocks. -/
private def blockLaw (hi : Function.Injective A) (hn : 0 < Fintype.card I) : Law n where
  mass S := if S ∈ univ.image A then 1 / (Fintype.card I : ℝ) else 0
  nonneg _ := by split <;> positivity
  total := by
    have hp : (Fintype.card I : ℝ) ≠ 0 := by positivity
    rw [← sum_filter]
    simp [card_image_of_injective _ hi, hp]

omit [DecidableEq I] in
private theorem uniform_error (hi : Function.Injective A) (hn : 0 < Fintype.card I)
    {f : X n → ℝ} {l : I → ℕ} (hf : ∀ i, f (A i) = l i) (g : X n → ℝ) (a : ℝ) :
    errorMass (blockLaw hi hn) f g a = errors a l (g ∘ A) / (Fintype.card I : ℝ) := by
  let E (S) := ¬ (g S ≤ f S ∧ f S ≤ a * g S)
  calc
    _ = ∑ S ∈ univ.image A, Cube.Stat.bit (E S) / (Fintype.card I : ℝ) := by
      rw [← show univ.filter (fun S => S ∈ univ.image A) = univ.image A by ext; simp,
        sum_filter]
      unfold errorMass prob
      apply sum_congr rfl
      intro S _
      by_cases h : E S <;> by_cases hs : S ∈ univ.image A <;>
        simp only [blockLaw, Cube.Stat.bit, E] at * <;> simp [h, hs]
    _ = _ := by
      rw [sum_image hi.injOn, ← sum_div]
      simp only [errors, Function.comp_apply, E, hf, correct]

private theorem training_random {f : Finset I → X n → ℝ} {a : ℝ} {m d r : ℕ}
    (hi : Function.Injective A) (hn : 0 < Fintype.card I)
    (hf : ∀ J i, f J (A i) = label d r J i) (ha : 0 ≤ a) (h : a * r < d)
    (hm : 4 * m ≤ Fintype.card I) (L : Learner n m)
    (hL : ∀ w, IsProbabilityMeasure (L w)) (s : Fin m → X n) (z : Fin m → I)
    (hz : ∀ i, A (z i) = s i) :
    (Fintype.card (Finset I) : ℝ) / 8 ≤
      ∑ J, (L (fun i => (s i, f J (s i)))
        {g | 1 / 4 < errorMass (blockLaw hi hn) (f J) g a}).toReal := by
  apply randomize (fun J i => (s i, f J (s i))) L hL
    (fun J => {g | 1 / 4 < errorMass (blockLaw hi hn) (f J) g a})
    (fun J => measurable_failure _ _ _)
  intro run
  let pred (v : Fin m → ℕ) := run (fun i => (s i, (v i : ℝ))) ∘ A
  apply (training_lower ha h z pred hn hm).trans
  apply sum_le_sum
  intro J _
  apply Cube.Stat.bit_mono
  intro hbad
  have hinput : (fun i => (s i, f J (s i))) =
      (fun i => (s i, ((label d r J ∘ z) i : ℝ))) := by
    funext i
    simp only [Function.comp_apply, ← hz i, hf]
  rw [Set.mem_ofPred_eq, uniform_error hi hn (hf J), hinput,
    lt_div_iff₀ (by positivity : 0 < (Fintype.card I : ℝ))]
  simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one, pred] using hbad

/-- Average over the IID sample before selecting the target pattern. -/
private theorem learning_from_labels {a : ℝ} {b d r : ℕ}
    (hn : 0 < Fintype.card I) (hb : 4 * b ≤ Fintype.card I)
    (ha : 1 ≤ a) (h : a * r < d)
    (f : Finset I → X n → ℝ) (hrank : ∀ J, Rank (f J))
    (hf : ∀ J i, f J (A i) = label d r J i) :
    HardLearning n b a := by
  have hi : Function.Injective A := by
    intro i j eq
    by_contra he
    have hsame := congrArg (f {i}) eq
    rw [hf, hf] at hsame
    simp only [label, mem_singleton, ite_true, ite_eq_right (Ne.symm he)] at hsame
    linarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) r)]
  let D := blockLaw hi hn
  refine ⟨D, ?_, ?_⟩
  · intro S T hS hT
    simp only [D, blockLaw] at hS hT ⊢
    split at hS <;> split at hT <;> simp_all only [ite_eq_left, lt_self_iff_false]
  intro m hm L hL
  let ν : Cube.Stat.Law (X n) := ⟨D.mass, D.nonneg, D.total⟩
  let ρ := ν.iid m
  let loss (s : Fin m → X n) (J : Finset I) :=
    (L (fun i => (s i, f J (s i))) {g | 1 / 4 < errorMass D (f J) g a}).toReal
  have per (s : Fin m → X n) (hs : 0 < ρ.p s) :
      (Fintype.card (Finset I) : ℝ) / 8 ≤ ∑ J, loss s J := by
    have pre (i : Fin m) : ∃ j, A j = s i := by
      have hpos : 0 < D.mass (s i) :=
        Cube.Stat.Law.factor_pos (ν := fun _ : Fin m => ν) hs i
      simp only [D, blockLaw] at hpos
      split at hpos
      · next hmem => exact (mem_image.mp hmem).imp fun _ ht => ht.2
      · exact False.elim (lt_irrefl _ hpos)
    choose z hz using pre
    exact training_random hi hn hf (by linarith) h ((Nat.mul_le_mul_left 4 hm).trans hb)
      L hL s z hz
  have hmean := ρ.mono_pos per
  rw [Cube.Stat.Law.const, Cube.Stat.Law.mean_sum] at hmean
  by_contra! nop
  have smaller (J : Finset I) : ρ.mean (fun s => loss s J) < 1 / 8 :=
    nop (f J) (hrank J)
  have bad := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Finset I)).Nonempty)
    fun J _ => smaller J
  rw [sum_const, card_univ, nsmul_eq_mul] at bad
  linarith only [hmean, bad]

/-- Explicit finite lower bound for arbitrary randomized rules, including
rules whose output distributions need not be discrete. -/
theorem hardLearning {n D b : ℕ} {a : ℝ} (hD : 5 ≤ D) (hn : (100000*D)^2 ≤ n)
    (hb : 4*b ≤ n^D) (ha : 1 ≤ a) (h : a < obstruction n D) : HardLearning n b a := by
  let r := lowRank n D
  let d := blockSize n r
  obtain ⟨hn1, hl, hr, hrn, hu, hm, _⟩ := size_parameters hD hn (show r = _ from rfl)
  obtain ⟨hrd, hdn, hs, he⟩ := block_parameters hr hrn (show d = _ from rfl)
  obtain ⟨L, hL, hS⟩ := enough_space hr hrd hs
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn0
  obtain ⟨A, hexp⟩ := exists_expansion (V := Fin n) (I := Fin (n^D)) hr
    (show d = r + (d-r) by omega) (by simpa using hdn) hL
    (by simpa using hS) (by simpa only [Fintype.card_fin] using hm)
  have hsep : a * r < d := by
    have ratio := h.trans_le (ratio_bound hl hr (by omega : 0 < D) hu he)
    rw [lt_div_iff₀ (by positivity)] at ratio
    linarith [show (0 : ℝ) < d by exact_mod_cast hr.trans_le hrd]
  choose M _ hM using realized hexp
  refine learning_from_labels (A := A) (by simpa using pow_pos hn0 D) (by simpa using hb)
    ha hsep (fun J => rankValue (M J)) (fun J => rankValue_rank _) ?_
  intro J i
  exact congrArg Nat.cast (congrFun (hM J) i)

theorem learning_rate (p : ℕ → ℕ) (hp : PolynomialBound p) :
    AtRate (fun n => HardLearning n (p n)) :=
  polynomial_rate hardLearning p hp

end CubeRoot
