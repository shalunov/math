import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Tactic.Linarith

/-!
The two probabilistic estimates of §6.  The outer and inner laws are already
conditioned on P and C.  No independence of the selected word and the outer
tape is required.  Only the last sample has the fair law on a chosen cell.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology Classical

namespace FirstJump.Observations

abbrev Tape := ℕ → Bool
abbrev Word (k : ℕ) := Fin k → Bool

def bits (k : ℕ) (x : Tape) : Word k := fun i => x i

/-- A blank has no successful samples. -/
def cell {k : ℕ} (w : Option (Word k)) : Set Tape := {u | w = some (bits k u)}

def Fair (ω : Measure Tape) : Prop :=
  ∀ (k : ℕ) (w : Word k), ω.real {x | ∀ i : Fin k, x i = w i} = ((2 : ℝ)^k)⁻¹

/-- A finite table whose input is a prefix of the coefficient tape alone. -/
structure Selector where
  k : ℕ
  l : ℕ
  table : Word l → Option (Word k)

def Selector.read (q : Selector) (r : Tape) : Option (Word q.k) :=
  q.table (bits q.l r)

def selected (q : Selector) (r : Tape) := cell (q.read r)

/-- Pointwise matching implies the almost-everywhere condition of §5. -/
def Matches (T : Tape → Tape) (q : Selector) :=
  ∀ r, q.read r = none ∨ q.read r = some (bits q.k (T r))

variable {k : ℕ} {ω : Measure Tape}
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem measurable_bits (k : ℕ) : Measurable (bits k) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

@[simp] theorem cell_none (k : ℕ) : cell (k := k) none = ∅ := by
  ext u
  simp [cell]

theorem cell_some (w : Word k) :
    cell (some w) = {u | ∀ i : Fin k, u i = w i} := by
  ext u
  simp only [cell, mem_ofPred_eq, Option.some.injEq]
  exact ⟨fun h i => congrFun h.symm i, fun h => (funext h).symm⟩

theorem cell_bits (k : ℕ) (x : Tape) :
    cell (some (bits k x)) = PiNat.cylinder x k := by
  ext u
  rw [cell_some, mem_ofPred_eq, PiNat.mem_cylinder_iff]
  exact ⟨fun h i hi => h ⟨i,hi⟩, fun h i => h i i.isLt⟩

theorem cell_measurable (w : Option (Word k)) : MeasurableSet (cell w) := by
  cases w with
  | none => simp
  | some w =>
    have e : cell (some w) = (bits k) ⁻¹' {w} := by
      ext u
      simp [cell, eq_comm]
    rw [e]
    exact (measurable_bits k) (measurableSet_singleton _)

private theorem graph_measurable {t : α → Option (Word k)}
    (ht : ∀ w, MeasurableSet {x | t x = some w}) :
    MeasurableSet {p : α × Tape | p.2 ∈ cell (t p.1)} := by
  have e : {p : α × Tape | p.2 ∈ cell (t p.1)} =
      ⋃ w : Word k, {x | t x = some w} ×ˢ cell (some w) := by
    ext p
    simp [cell]
  rw [e]
  exact MeasurableSet.iUnion fun w => (ht w).prod (cell_measurable _)

private theorem read_measurable {r : α → Tape} (hr : Measurable r)
    (q : Selector) (w : Word q.k) : MeasurableSet {x | q.read (r x) = some w} :=
  ((measurable_bits q.l).comp hr) (Set.to_countable {b | q.table b = some w}).measurableSet

/-- The chance of the event given an outer/inner pair, for a possibly blank word. -/
def score (ω : Measure Tape) (V : Set (α × Tape)) {k : ℕ} (t : α → Option (Word k))
    (x : α) : ℝ :=
  2^k * ω.real (cell (t x) ∩ Prod.mk x ⁻¹' V)

theorem score_measurable [IsFiniteMeasure ω] {V : Set (α × Tape)} (hV : MeasurableSet V)
    {t : α → Option (Word k)} (ht : ∀ w, MeasurableSet {x | t x = some w}) :
    Measurable (score ω V t) :=
  measurable_const.mul (measurable_measure_prodMk_left
    (ν := ω) ((graph_measurable ht).inter hV)).ennreal_toReal

section
omit [MeasurableSpace α]

theorem score_nonneg (ω : Measure Tape) (V : Set (α × Tape))
    (t : α → Option (Word k)) (x : α) : 0 ≤ score ω V t x :=
  mul_nonneg (by positivity) measureReal_nonneg

theorem score_le_one [IsFiniteMeasure ω] (hω : Fair ω) (V : Set (α × Tape))
    (t : α → Option (Word k)) (x : α) : score ω V t x ≤ 1 := by
  unfold score
  refine (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left)
    (show (0:ℝ) ≤ 2^k by positivity)).trans ?_
  cases t x with
  | none => simp
  | some w => rw [cell_some, hω, mul_inv_cancel₀ (by positivity)]

/-- Inclusion modulo null sets remains valid for every selected cylinder. -/
theorem score_mono [IsFiniteMeasure ω] {V W : Set (α × Tape)}
    (t : α → Option (Word k)) (x : α)
    (h : ω ((Prod.mk x ⁻¹' V) \ (Prod.mk x ⁻¹' W)) = 0) :
    score ω V t x ≤ score ω W t x := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact measure_mono_ae (ae_le_set_inter (Filter.EventuallyLE.rfl) (ae_le_set.mpr h))

end

/-- O at a fixed level.  V is the observed membership event on ((R,s),u). -/
def observed (μ : Measure α) (ν : Measure β) (ω : Measure Tape) (r : α → Tape)
    (V : Set ((α × β) × Tape)) (q : Selector) : ℝ :=
  ∫ p, score ω V (fun p => q.read (r p.1)) p ∂μ.prod ν

/-- The conditional average of B occurring on the right-hand side of (10). -/
def estimated (μ : Measure α) (ν : Measure β) (ω : Measure Tape) (r : α → Tape)
    (W : Set ((α × β) × Tape)) (q : Selector) : ℝ :=
  ∫ R, 2^q.k * ∫ u in selected q (r R), ν.real {s | ((R,s),u) ∈ W} ∂ω ∂μ

/-- The inner good set may depend on the outer sample.  The proof does not
need a jointly measurable choice of the good sets. -/
def Good (μ : Measure α) (ν : Measure β) (P : α → β → Prop) :=
  ∃ A : Set α, 99/100 < μ.real A ∧ ∀ R ∈ A, ∃ B : Set β,
    99/100 < ν.real B ∧ ∀ s ∈ B, P R s

variable {μ : Measure α} {ν : Measure β}

private theorem integrable_unit [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Measurable f) (b : ∀ x, f x ∈ Icc (0:ℝ) 1) : Integrable f μ := by
  refine (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (b x).1]
    exact (b x).2

private theorem integral_unit [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Measurable f) (b : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    (∫ x, f x ∂μ) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg fun x => (b x).1, ?_⟩
  have h := integral_mono (integrable_unit (μ := μ) hf b) (integrable_const (1:ℝ))
    (fun x => (b x).2)
  simpa using h

private theorem integral_le_exception [IsProbabilityMeasure μ] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, f x ∈ Icc (0:ℝ) 1) (bg : ∀ x, g x ∈ Icc (0:ℝ) 1)
    {δ : ℝ} (hδ : 0 ≤ δ) {A : Set α} (hA : 99/100 < μ.real A)
    (h : ∀ x ∈ A, f x ≤ g x + δ) :
    (∫ x, f x ∂μ) ≤ (∫ x, g x ∂μ) + δ + 1/100 := by
  let U := {x | f x ≤ g x + δ}
  have hU : MeasurableSet U := measurableSet_le hf (hg.add measurable_const)
  have big : 99/100 < μ.real U := hA.trans_le (measureReal_mono h)
  have hi : Integrable (Uᶜ.indicator (1 : α → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hU.compl
  have hp : ∀ x, f x ≤ g x + δ + Uᶜ.indicator (1 : α → ℝ) x := by
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hx), add_zero]
      exact hx
    rw [indicator_of_mem (mem_compl hx), Pi.one_apply]
    linarith [(bf x).2, (bg x).1]
  have ig : Integrable g μ := integrable_unit hg bg
  have m := integral_mono (integrable_unit hf bf) ((ig.add (integrable_const δ)).add hi) hp
  simp only [Pi.add_apply] at m
  have igd : Integrable (fun x => g x + δ) μ := ig.add (integrable_const δ)
  rw [integral_add igd hi, integral_add ig (integrable_const δ),
      integral_const, probReal_univ, one_smul, integral_indicator_one hU.compl,
      probReal_compl_eq_one_sub hU] at m
  linarith

/-- Two applications of the one-percent estimate, first within each good
outer fiber, then to the outer integral. -/
private theorem compare [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : α × β → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, f x ∈ Icc (0:ℝ) 1) (bg : ∀ x, g x ∈ Icc (0:ℝ) 1)
    {P : α → β → Prop} (h : Good μ ν P)
    (hle : ∀ R s, P R s → f (R,s) ≤ g (R,s)) :
    (∫ p, f p ∂μ.prod ν) ≤ (∫ p, g p ∂μ.prod ν) + 2/100 := by
  obtain ⟨A,hA,hB⟩ := h
  rw [integral_prod _ (integrable_unit hf bf), integral_prod _ (integrable_unit hg bg)]
  have hfm (R : α) : Measurable fun s => f (R,s) := hf.comp measurable_prodMk_left
  have hgm (R : α) : Measurable fun s => g (R,s) := hg.comp measurable_prodMk_left
  have m := integral_le_exception
    (hf.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
    (hg.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
    (fun R => integral_unit (hfm R) (fun s => bf (R,s)))
    (fun R => integral_unit (hgm R) (fun s => bg (R,s)))
    (show (0:ℝ) ≤ 1/100 by norm_num) hA
  have hm : ∀ R ∈ A, (∫ s, f (R,s) ∂ν) ≤ (∫ s, g (R,s) ∂ν) + 1/100 := by
    intro R hR
    obtain ⟨B,hB',hp⟩ := hB R hR
    simpa only [add_zero] using integral_le_exception (hfm R) (hgm R)
      (fun s => bf (R,s)) (fun s => bg (R,s)) le_rfl hB'
      (fun s hs => (hle _ _ (hp s hs)).trans_eq (add_zero _).symm)
  linarith [m hm]

private theorem slice_swap [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {U : Set (α × β)} (hU : MeasurableSet U) :
    (∫ x, ν.real (Prod.mk x ⁻¹' U) ∂μ) =
      ∫ y, μ.real ((fun x => (x,y)) ⁻¹' U) ∂ν := by
  unfold Measure.real
  rw [integral_toReal (measurable_measure_prodMk_left hU).aemeasurable
        (Eventually.of_forall fun _ => measure_lt_top _ _),
      ← Measure.prod_apply hU, Measure.prod_apply_symm hU,
      integral_toReal (measurable_measure_prodMk_right hU).aemeasurable
        (Eventually.of_forall fun _ => measure_lt_top _ _)]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ω]
  {r : α → Tape} {V W : Set ((α × β) × Tape)}

/-- Interchange s and u for each fixed R.  The last law is restricted to
the chosen cylinder before applying Fubini. -/
theorem observed_eq_estimated (hω : Fair ω) (hr : Measurable r)
    (hW : MeasurableSet W) (q : Selector) :
    observed μ ν ω r W q = estimated μ ν ω r W q := by
  have m := score_measurable (ω := ω) hW (read_measurable (hr.comp measurable_fst) q)
  unfold observed estimated
  simp only [Function.comp_def] at m
  rw [integral_prod _ (integrable_unit m
    (fun p => ⟨score_nonneg _ _ _ p,score_le_one hω _ _ p⟩))]
  refine integral_congr_ae (Eventually.of_forall fun R => ?_)
  let U := {p : β × Tape | ((R,p.1),p.2) ∈ W}
  have hU : MeasurableSet U :=
    hW.preimage ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have swap := slice_swap (μ := ν) (ν := ω.restrict (selected q (r R))) hU
  have msel : MeasurableSet (selected q (r R)) := cell_measurable _
  simp only [measureReal_restrict_apply' msel, inter_comm _ (selected q (r R))] at swap
  simp only [score, integral_const_mul]
  exact congrArg (fun a => (2 : ℝ)^q.k * a) swap

/-- The bound in §6 for every selector. -/
theorem bound (hω : Fair ω) (hr : Measurable r) (hV : MeasurableSet V)
    (hW : MeasurableSet W)
    (h : Good μ ν (fun R s =>
      ω ((Prod.mk (R,s) ⁻¹' V) \ (Prod.mk (R,s) ⁻¹' W)) = 0))
    (q : Selector) :
    observed μ ν ω r V q ≤ estimated μ ν ω r W q + 2/100 := by
  rw [← observed_eq_estimated hω hr hW q]
  apply compare (score_measurable hV (read_measurable (hr.comp measurable_fst) q))
    (score_measurable hW (read_measurable (hr.comp measurable_fst) q))
    (fun p => ⟨score_nonneg _ _ _ p,score_le_one hω _ _ p⟩)
    (fun p => ⟨score_nonneg _ _ _ p,score_le_one hω _ _ p⟩) h
  exact fun R s hs => score_mono _ (R,s) hs

instance : Countable Selector := by
  let pack (q : Selector) : Σ k l : ℕ, Word l → Option (Word k) := ⟨q.k,q.l,q.table⟩
  apply Function.Injective.countable (f := pack)
  rintro ⟨k,l,t⟩ ⟨k',l',t'⟩ e
  cases e
  rfl

private theorem eventually_cylinder {x : Tape} {A : Set Tape} (hx : A ∈ 𝓝 x) :
    ∀ᶠ k in atTop, PiNat.cylinder x k ⊆ A := by
  obtain ⟨_,⟨y,n,rfl⟩,hy,hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).mem_nhds_iff.mp hx
  rw [← PiNat.mem_cylinder_iff_eq.mp hy] at hsub
  exact (eventually_ge_atTop n).mono fun _ h => (PiNat.cylinder_anti x h).trans hsub

/-- All tapes extending the input word have the indicated output prefix. -/
def Forced (T : Tape → Tape) {l k : ℕ} (a : Word l) (w : Word k) :=
  ∀ r, bits l r = a → w = bits k (T r)

/-- The table is chosen as a finite object.  No effective decision procedure
for the universal quantifier in Forced is required. -/
def matchingTable (T : Tape → Tape) (k l : ℕ) : Selector :=
  ⟨k, l, fun a => if h : ∃ w : Word k, Forced T a w then some h.choose else none⟩

theorem matchingTable_matches (T : Tape → Tape) (k l : ℕ) :
    Matches T (matchingTable T k l) := by
  intro r
  by_cases h : ∃ w : Word k, Forced T (bits l r) w
  · right
    simp only [Selector.read, matchingTable, dite_eq_left h]
    exact congrArg some (h.choose_spec r rfl)
  left
  simp only [Selector.read, matchingTable, dite_eq_right h]

/-- Refinement makes a matching table nonblank at each continuity point. -/
theorem eventually_read {T : Tape → Tape} {x : Tape} (hx : ContinuousAt T x) (k : ℕ) :
    ∀ᶠ l in atTop, (matchingTable T k l).read x = some (bits k (T x)) := by
  have nh := (PiNat.isOpen_cylinder (fun _ => Bool) (T x) k).mem_nhds
    (PiNat.self_mem_cylinder (T x) k)
  filter_upwards [eventually_cylinder (hx.preimage_mem_nhds nh)] with l hl
  have forced : ∃ w : Word k, Forced T (bits l x) w := by
    refine ⟨bits k (T x),fun y hy => ?_⟩
    have e : y ∈ PiNat.cylinder x l := by
      rw [← cell_bits]
      exact congrArg some hy.symm
    have e' : T y ∈ PiNat.cylinder (T x) k := hl e
    rw [← cell_bits] at e'
    exact Option.some.inj e'
  simp only [Selector.read, matchingTable, dite_eq_left forced]
  exact congrArg some (forced.choose_spec x rfl)

private theorem integral_eventually
    {f : ℕ → α → ℝ} {g : α → ℝ}
    (m : ∀ n, Measurable (f n)) (b : ∀ n x, f n x ∈ Icc (0:ℝ) 1)
    (e : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, g x = f n x)
    {c : ℝ} (hc : c < ∫ x, g x ∂μ) : ∃ n, c < ∫ x, f n x ∂μ := by
  have t : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (m n).aestronglyMeasurable) (integrable_const _)
    · intro n
      filter_upwards with x
      rw [Real.norm_of_nonneg (b n x).1]
      exact (b n x).2
    filter_upwards [e] with x hx
    exact tendsto_const_nhds.congr' hx
  exact (t.eventually (lt_mem_nhds hc)).exists

omit [MeasurableSpace α] in
private theorem indicator_unit (H : Set α) (x : α) :
    H.indicator (1 : α → ℝ) x ∈ Icc (0:ℝ) 1 := by
  by_cases h : x ∈ H <;> simp [h]

private theorem success_mass {H : Set (α × β)} (hH : MeasurableSet H)
    (h : Good μ ν (fun R s => (R,s) ∈ H)) :
    19/20 < ∫ p, H.indicator (1 : α × β → ℝ) p ∂μ.prod ν := by
  have b := compare (f := fun _ => (1:ℝ)) measurable_const
    (g := H.indicator (1 : α × β → ℝ)) (measurable_const.indicator hH)
    (fun _ => ⟨zero_le_one,le_rfl⟩) (indicator_unit H) h
    (fun _ _ e => by rw [indicator_of_mem e]; exact le_rfl)
  rw [integral_const,probReal_univ,one_smul] at b
  linarith

/-- The score for the full, correct k-bit prefix, before table approximation. -/
def through (ω : Measure Tape) (V : Set (α × Tape)) (y : α → Tape) (k : ℕ) :=
  score ω V (fun x => some (bits k (y x)))

private theorem through_measurable {U : Set (α × Tape)} {y : α → Tape}
    (hU : MeasurableSet U) (hy : Measurable y) (k : ℕ) : Measurable (through ω U y k) := by
  apply score_measurable hU
  intro w
  simp only [Option.some.injEq]
  exact ((measurable_bits k).comp hy) (measurableSet_singleton _)

omit [MeasurableSpace α] [IsProbabilityMeasure ω] in
theorem through_eventually {U : Set (α × Tape)} {y : α → Tape} (hω : Fair ω)
    (x : α) (hU : IsOpen (Prod.mk x ⁻¹' U)) (hy : (x,y x) ∈ U) :
    ∀ᶠ k in atTop, through ω U y k x = 1 := by
  filter_upwards [eventually_cylinder (hU.mem_nhds (show y x ∈ Prod.mk x ⁻¹' U from hy))]
    with k hk
  unfold through score
  rw [cell_bits, inter_eq_left.mpr hk, ← cell_bits, cell_some, hω, mul_inv_cancel₀ (by positivity)]

/-- First pick k using the open event alone.  A correct prefix obtains full
conditional probability on every successful pair once k is large enough
for that pair.  We retain only successful pairs for dominated convergence. -/
private theorem prefix_estimate {U : Set (α × Tape)} {y : α → Tape}
    (hω : Fair ω) (hU : MeasurableSet U) (hy : Measurable y)
    (ho : ∀ x, IsOpen (Prod.mk x ⁻¹' U))
    (hm : 19/20 < ∫ x, {a | (a,y a) ∈ U}.indicator (1 : α → ℝ) x ∂μ) :
    ∃ k, 19/20 < ∫ x, through ω U y k x ∂μ := by
  let H := {a | (a,y a) ∈ U}
  have hH : MeasurableSet H := hU.preimage (measurable_id.prodMk hy)
  let f := fun k => H.indicator (through ω U y k)
  have fm : ∀ k, Measurable (f k) := fun k => (through_measurable hU hy k).indicator hH
  have fb : ∀ k x, f k x ∈ Icc (0:ℝ) 1 := by
    intro k x
    by_cases hx : x ∈ H
    · rw [show f k x = _ from indicator_of_mem hx (through ω U y k)]
      exact ⟨score_nonneg _ _ _ _,score_le_one hω _ _ _⟩
    simp [f,hx]
  have e : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, H.indicator (1 : α → ℝ) x = f k x := by
    filter_upwards with x
    by_cases hx : x ∈ H
    · filter_upwards [through_eventually (U := U) (y := y) hω x (ho x) hx] with k hk
      simp [f,hx,hk]
    exact Eventually.of_forall fun _ => by simp [f,hx]
  obtain ⟨k,hk⟩ := integral_eventually fm fb e hm
  have tm : Measurable (through ω U y k) := through_measurable hU hy k
  have tb : ∀ x, through ω U y k x ∈ Icc (0:ℝ) 1 :=
    fun _ => ⟨score_nonneg _ _ _ _,score_le_one hω _ _ _⟩
  refine ⟨k,hk.trans_le (integral_mono (integrable_unit (fm k) (fb k))
    (integrable_unit tm tb) ?_)⟩
  intro x
  by_cases hx : x ∈ H
  · simp [f,hx]
  simpa [f,hx] using (tb x).1

/-- The lower estimate in §6, using a table depending only on r.  The
continuity assumption applies almost surely for the conditioned outer law. -/
theorem hit {T : Tape → Tape} (hω : Fair ω) (hr : Measurable r) (hT : Measurable T)
    (ha : ∀ᵐ R ∂μ, ContinuousAt T (r R)) (hV : MeasurableSet V)
    (ho : ∀ p, IsOpen (Prod.mk p ⁻¹' V))
    (h : Good μ ν (fun R s => ((R,s),T (r R)) ∈ V)) :
    ∃ q, Matches T q ∧ 9/10 < observed μ ν ω r V q := by
  let y : α × β → Tape := fun p => T (r p.1)
  have hy : Measurable y := hT.comp (hr.comp measurable_fst)
  have hm : MeasurableSet {p | (p,y p) ∈ V} := hV.preimage (measurable_id.prodMk hy)
  obtain ⟨k,hk⟩ := prefix_estimate hω hV hy ho (success_mass hm h)
  let f (l : ℕ) := score ω V (fun p => (matchingTable T k l).read (r p.1))
  have fm : ∀ l, Measurable (f l) :=
    fun l => score_measurable hV (read_measurable (hr.comp measurable_fst) (matchingTable T k l))
  have fb : ∀ l p, f l p ∈ Icc (0:ℝ) 1 :=
    fun _ _ => ⟨score_nonneg _ _ _ _,score_le_one hω _ _ _⟩
  have e : ∀ᵐ p ∂μ.prod ν, ∀ᶠ l in atTop, through ω V y k p = f l p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha] with p hp
    filter_upwards [eventually_read hp k] with l hl
    change (2:ℝ)^k * ω.real (cell (some (bits k (T (r p.1)))) ∩ Prod.mk p ⁻¹' V) =
      2^k * ω.real (cell ((matchingTable T k l).read (r p.1)) ∩ Prod.mk p ⁻¹' V)
    rw [hl]
    rfl
  obtain ⟨l,hl⟩ := integral_eventually fm fb e hk
  exact ⟨matchingTable T k l, matchingTable_matches T k l,
    (show (9:ℝ)/10 < 19/20 by norm_num).trans hl⟩

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Good.mono {P Q : α → β → Prop} (h : Good μ ν P)
    (f : ∀ R s, P R s → Q R s) : Good μ ν Q := by
  obtain ⟨A,hA,m⟩ := h
  refine ⟨A,hA,fun R hR => ?_⟩
  obtain ⟨B,hB,g⟩ := m R hR
  exact ⟨B,hB,fun s hs => f R s (g s hs)⟩

/-- One pair of conditional laws and one event of successful pairs work for
all levels.  At each level the matching table may be chosen afresh. -/
theorem positive_observations {ι : Type*} {T : Tape → Tape}
    {V W : ι → Set ((α × β) × Tape)}
    (hω : Fair ω) (hr : Measurable r) (hT : Measurable T)
    (ha : ∀ᵐ R ∂μ, ContinuousAt T (r R))
    (hV : ∀ n, MeasurableSet (V n)) (hW : ∀ n, MeasurableSet (W n))
    (ho : ∀ n p, IsOpen (Prod.mk p ⁻¹' V n))
    (h : Good μ ν (fun R s => ∀ n, ((R,s),T (r R)) ∈ V n ∧
      ω ((Prod.mk (R,s) ⁻¹' V n) \ (Prod.mk (R,s) ⁻¹' W n)) = 0)) :
    (∀ n q, observed μ ν ω r (V n) q ≤ estimated μ ν ω r (W n) q + 2/100) ∧
    (∀ n, ∃ q, Matches T q ∧ 9/10 < observed μ ν ω r (V n) q) :=
  ⟨fun n => bound hω hr (hV n) (hW n) (h.mono fun _ _ e => (e n).2),
   fun n => hit hω hr hT ha (hV n) (ho n) (h.mono fun _ _ e => (e n).1)⟩

end FirstJump.Observations
