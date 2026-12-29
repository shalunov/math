import RR.Saturation
import RR.Radius
import RR.Words
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open RR.Enum RR.Transport
namespace RR.Prune
noncomputable section

variable {I S : Type} [Fintype I] [Fintype S]

def fraction (T : I → Tape → Tape) (B : Set Tape) (v : Tape) : ℝ :=
  (count (fun i => T i v ∈ B) : ℝ) / Fintype.card I

def crowd (T : I → Tape → Tape) (B : Set Tape) : Set Tape :=
  {v | Fintype.card I ≤ 8 * count (fun i => T i v ∈ B)}

def Variance (T : I → Tape → Tape) : Prop := ∀ B, MeasurableSet B →
  (∫ v, (fraction T B v - fairHaar.real B)^2 ∂fairHaar) ≤
    4 / (Fintype.card I : ℝ) * fairHaar.real B

theorem crowd_mono (T : I → Tape → Tape) : Monotone (crowd T) :=
  fun _ _ s _ h => h.trans (Nat.mul_le_mul_left _ (count_mono fun _ u => s u))

theorem crowd_union (T : I → Tape → Tape) (B : ℕ → Set Tape) (h : Monotone B) :
    crowd T (⋃ n, B n) ⊆ ⋃ n, crowd T (B n) := by
  intro v hv
  have e : ∀ᶠ n in atTop, ∀ i, T i v ∈ ⋃ n, B n → T i v ∈ B n := by
    apply eventually_all.mpr
    intro i
    by_cases t : T i v ∈ ⋃ n, B n
    · obtain ⟨n,d⟩ := mem_iUnion.mp t
      exact (eventually_ge_atTop n).mono fun _ le _ => h le d
    exact Eventually.of_forall fun _ p => (t p).elim
  obtain ⟨n,g⟩ := e.exists
  exact mem_iUnion.mpr ⟨n,le_trans hv (Nat.mul_le_mul_left 8 (count_mono g))⟩

theorem count_meas {T : I → Tape → Tape} (t : ∀ i, Measurable (T i))
    {B : Set Tape} (b : MeasurableSet B) :
    Measurable (fun v => count (fun i => T i v ∈ B)) := by
  let f (v : Tape) (i : I) := decide (T i v ∈ B)
  have m : Measurable f := by
    apply Measurable.of_eval
    intro i
    apply measurable_to_countable'
    intro w
    change MeasurableSet {v | decide (T i v ∈ B) = w}
    cases w with
    | true => simp only [decide_eq_true_eq]; exact b.preimage (t i)
    | false => simp only [decide_eq_false_iff_not]; exact (b.preimage (t i)).compl
  simpa [Function.comp_def,f] using
    (measurable_of_countable (fun z : I → Bool => count (fun i => z i = true))).comp m

theorem crowd_meas {T : I → Tape → Tape} (t : ∀ i, Measurable (T i))
    {B : Set Tape} (b : MeasurableSet B) : MeasurableSet (crowd T B) :=
  (Set.to_countable {k : ℕ | Fintype.card I ≤ 8 * k}).measurableSet.preimage (count_meas t b)

def factor (k : ℕ) : ℝ := 4 / k / (1/8-1/256)^2

theorem chebyshev {T : I → Tape → Tape} (t : ∀ i, Measurable (T i)) (d : Variance T)
    (i : 0 < Fintype.card I) {B : Set Tape} (b : MeasurableSet B)
    (l : fairHaar.real B ≤ 1/256) :
    fairHaar.real (crowd T B) ≤ factor (Fintype.card I) * fairHaar.real B := by
  let k : ℝ := (1/8-1/256)^2
  have c := crowd_meas t b
  have x : (0 : ℝ) < Fintype.card I := by exact_mod_cast i
  have m : Measurable (fraction T B) := ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (count_meas t b)).div_const _
  have u : Integrable (fun v => (fraction T B v - fairHaar.real B)^2) fairHaar := by
    apply (integrable_const (1:ℝ)).mono' (((m.sub measurable_const).pow_const 2).aestronglyMeasurable)
    filter_upwards with v
    have a : fraction T B v ≤ 1 := by
      apply (div_le_iff₀ x).mpr
      rw [one_mul]
      exact_mod_cast (Finset.card_le_univ _ : count (fun i => T i v ∈ B) ≤ Fintype.card I)
    have r : 0 ≤ fraction T B v := by unfold fraction; positivity
    have s := measureReal_nonneg (μ:=fairHaar) (s:=B)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change (fraction T B v - fairHaar.real B)^2 ≤ 1
    nlinarith [mul_nonneg (show 0 ≤ 1 - (fraction T B v - fairHaar.real B) by linarith) (show 0 ≤ 1 + (fraction T B v - fairHaar.real B) by linarith)]
  have g : fairHaar.real (crowd T B) * k ≤ 4 / Fintype.card I * fairHaar.real B := by
    refine le_trans ?_ (d B b)
    rw [← smul_eq_mul,← integral_indicator_const k c]
    apply integral_mono ((integrable_const k).indicator c) u
    intro v
    by_cases h : v ∈ crowd T B
    · rw [indicator_of_mem h]
      have a : 1/8 ≤ fraction T B v := by
        apply (le_div_iff₀ x).mpr
        have q : (Fintype.card I : ℝ) ≤ 8 * (count (fun i => T i v ∈ B) : ℝ) := by
          exact_mod_cast (show Fintype.card I ≤ 8 * count (fun i => T i v ∈ B) from h)
        linarith
      unfold k
      nlinarith
    rw [indicator_of_notMem h]
    exact sq_nonneg _
  unfold factor
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < (1/8-1/256)^2)).mpr g

end
end RR.Prune

namespace RR.Prune
noncomputable section
variable {S I : Type} [Fintype S] [Fintype I]
variable (P : S → Tape → Tape) (R : I → Tape → Tape) (b : S → Tape → Tape)

def spill (B : Set Tape) : Set Tape :=
  crowd P B ∪ crowd R B ∪ ⋃ s, b s ⁻¹' crowd R B

theorem spill_mono : Monotone (spill P R b) := by
  intro A B h
  apply union_subset_union (union_subset_union (crowd_mono P h) (crowd_mono R h))
  exact iUnion_mono fun _ => preimage_mono (crowd_mono R h)

theorem spill_limit (A : ℕ → Set Tape) (h : Monotone A) :
    spill P R b (⋃ n, A n) ⊆ ⋃ n, spill P R b (A n) := by
  rintro v ((a|a)|a)
  · obtain ⟨n,e⟩ := mem_iUnion.mp (crowd_union P A h a)
    exact mem_iUnion.mpr ⟨n,.inl (.inl e)⟩
  · obtain ⟨n,e⟩ := mem_iUnion.mp (crowd_union R A h a)
    exact mem_iUnion.mpr ⟨n,.inl (.inr e)⟩
  obtain ⟨s,u⟩ := mem_iUnion.mp a
  obtain ⟨n,e⟩ := mem_iUnion.mp (crowd_union R A h (show b s v ∈ _ from u))
  exact mem_iUnion.mpr ⟨n,.inr (mem_iUnion.mpr ⟨s,e⟩)⟩

theorem spill_bound (p : ∀ s, Measurable (P s)) (r : ∀ i, Measurable (R i))
    (t : ∀ s, MeasurePreserving (b s) fairHaar fairHaar)
    (d : Fintype.card S = 2^18) (e : Fintype.card I = 2^36)
    (hp : Variance P) (hr : Variance R)
    {A : Set Tape} (a : MeasurableSet A) (l : fairHaar.real A ≤ 1/256) :
    MeasurableSet (spill P R b A) ∧ fairHaar.real (spill P R b A) ≤ fairHaar.real A/2 := by
  have v := crowd_meas r a
  refine ⟨((crowd_meas p a).union v).union
    (MeasurableSet.iUnion fun s => v.preimage (t s).measurable),?_⟩
  have g (s : S) : fairHaar.real (b s ⁻¹' crowd R A) = fairHaar.real (crowd R A) := by
    rw [Measure.real,(t s).measure_preimage v.nullMeasurableSet]; rfl
  have y := measureReal_iUnion_fintype_le (μ:=fairHaar) (fun s => b s ⁻¹' crowd R A)
  simp only [g,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,d] at y
  have x := chebyshev p hp (by rw [d]; norm_num) a l
  have z := chebyshev r hr (by rw [e]; norm_num) a l
  unfold factor at x z
  rw [d] at x
  rw [e] at z
  refine (measureReal_union_le _ _).trans ((add_le_add (measureReal_union_le _ _) y).trans ?_)
  have q := measureReal_nonneg (μ:=fairHaar) (s:=A)
  norm_num at x z ⊢
  linarith

def iter (A : Set Tape) : ℕ → Set Tape
  | 0 => A
  | n+1 => A ∪ spill P R b (iter A n)

theorem prune (p : ∀ s, Measurable (P s)) (r : ∀ i, Measurable (R i))
    (t : ∀ s, MeasurePreserving (b s) fairHaar fairHaar)
    (d : Fintype.card S = 2^18) (e : Fintype.card I = 2^36)
    (hp : Variance P) (hr : Variance R)
    {A : Set Tape} (a : MeasurableSet A) (l : fairHaar.real A ≤ 1/512) :
    ∃ B, MeasurableSet B ∧ fairHaar.real B ≤ 1/256 ∧ A ⊆ B ∧ spill P R b B ⊆ B := by
  let T := iter P R b A
  have m : Monotone T := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact subset_union_left
    | succ n ih => exact union_subset_union (Subset.refl _) (spill_mono P R b ih)
  have w (n : ℕ) : MeasurableSet (T n) ∧ fairHaar.real (T n) ≤ 1/256 := by
    induction n with
    | zero => exact ⟨a,le_trans l (by norm_num)⟩
    | succ n ih =>
      obtain ⟨u,g⟩ := spill_bound P R b p r t d e hp hr ih.1 ih.2
      refine ⟨a.union u,(measureReal_union_le A (spill P R b (T n))).trans ?_⟩
      linarith [ih.2]
  refine ⟨⋃ n, T n,MeasurableSet.iUnion fun n => (w n).1,?_,subset_iUnion T 0,
    (spill_limit P R b T m).trans ?_⟩
  · have y := tendsto_measure_iUnion_atTop (μ:=fairHaar) m
    have z := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp y
    exact le_of_tendsto z (Eventually.of_forall fun n => (w n).2)
  exact iUnion_subset fun n => subset_union_right.trans (subset_iUnion T (n+1))

end
end RR.Prune
