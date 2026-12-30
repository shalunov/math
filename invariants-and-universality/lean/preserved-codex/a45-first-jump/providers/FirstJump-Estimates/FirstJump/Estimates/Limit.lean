import FirstJump.Estimates.Uniform
import FirstJump.Estimates.Fatou

/-! Uniform continuous upper estimates at a fixed strip. All inputs are
laws of scalar maps, finite sampling data and properties of the earlier fields. -/
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
noncomputable section
namespace FirstJump.Estimates

structure Schedule where
  v : ℕ → Family
  vertices : ℕ → Finset Tape
  stage : ∀ d, Stage (v d) (vertices d)
  actual : Family
  cont : Continuous (Function.uncurry actual)
  limit : ∀ x R, Tendsto (fun d => v d x R) atTop (𝓝 (actual x R))
  lists : ℕ → Lists
  history : ∀ d P, IsClopen P → Settled P d → (lists d).History P (v d) (v (d+1))

/-- For a single level we need no asymptotic bound on its L¹ mass. -/
structure Row (s : Schedule) (H : Field) : Prop where
  integrable : ∀ a, Integrable (H a) ν
  drift : ∀ d, (s.lists d).drift H ≤ half d

def finiteMean (s : Schedule) (T : Tape → Tape → Tape) (P : Set Pair) (H : Field)
    (q : Selector) (d : ℕ) (x w : Tape) : ℝ :=
  mean q P (fun r => T r w) (s.v d x) H

def S (s : Schedule) (T : Tape → Tape → Tape) (P : Set Pair) (H : Field)
    (q : Selector) (x w : Tape) : ℝ :=
  (ν.real P)⁻¹ * limUnder atTop (fun d => raw q P (fun r => T r w) (s.v d x) H)

variable {s : Schedule} {P : Set Pair} {H B : Field} {T : Tape → Tape → Tape}
  {I : Set Tape} {c : ℝ≥0∞} {q : Selector} {f : Tape → Tape}

theorem Row.step (h : Row s H) (hp : IsClopen P) (hc : c ≠ ∞)
    (hf : Measurable f) (hl : q.law.map (lift f) ≤ c • ν) {d : ℕ} (hd : Settled P d)
    (x : Tape) :
    |raw q P f (s.v (d+1) x) H - raw q P f (s.v d x) H| ≤ c.toReal * half d :=
  (raw_step hp.isClosed.measurableSet hc hf hl (s.stage d) (s.stage (d+1))
    (s.history d P hp hd) h.integrable x).trans
    (mul_le_mul_of_nonneg_left (h.drift d) ENNReal.toReal_nonneg)

theorem Row.raw_uniform (h : Row s H) (ht : Marginal T I c) (hp : IsClopen P) (q : Selector) :
    TendstoUniformly (fun d (p : Tape × ↥I) =>
      raw q P (fun r => T r p.2.val) (s.v d p.1) H)
      (fun p => limUnder atTop (fun d => raw q P (fun r => T r p.2.val) (s.v d p.1) H))
      atTop := by
  apply uniform_limit (C := ((2 : ℝ≥0∞)^q.k * c).toReal) ENNReal.toReal_nonneg
  filter_upwards [eventually_settled hp] with d hd
  exact fun p => h.step hp (ht.cost q) (ht.meas _ p.2.property) (ht.selected q p.2) hd p.1

theorem Row.uniform (h : Row s H) (ht : Marginal T I c) (hp : IsClopen P) (q : Selector) :
    TendstoUniformly (fun d (p : Tape × ↥I) => finiteMean s T P H q d p.1 p.2.val)
      (fun p => S s T P H q p.1 p.2.val) atTop := by
  have a : UniformContinuous (fun t : ℝ => (ν.real P)⁻¹ * t) :=
    (uniformContinuous_id (α := ℝ)).const_smul (ν.real P)⁻¹
  exact a.comp_tendstoUniformly (h.raw_uniform ht hp q)

theorem Row.continuous (h : Row s H) (ht : Marginal T I c) (hp : IsClopen P) (q : Selector) :
    Continuous (fun p : Tape × ↥I => S s T P H q p.1 p.2.val) := by
  exact (h.uniform ht hp q).continuous (Frequently.of_forall fun d =>
    ((s.stage d).raw_continuous q hp.isClosed.measurableSet ht h.integrable).const_mul _)

theorem Row.lower (h : Row s H) (ht : Marginal T I c) (hp : IsClopen P)
    (hB : LowerSemicontinuous (Function.uncurry B))
    (h01 : ∀ a y, B a y ∈ Icc (0 : ℝ) 1) (hmaj : ∀ a, B a ≤ᵐ[ν] H a)
    (q : Selector) (x w : Tape) (hw : w ∈ I) :
    mean q P (fun r => T r w) (s.actual x) B ≤ S s T P H q x w := by
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr measureReal_nonneg)
  exact Estimates.lower hp.isClosed.measurableSet (ht.cost q) (ht.meas w hw)
    (ht.selected q ⟨w,hw⟩) s.stage h.integrable hB h01 hmaj x
    (s.cont.measurable.comp (measurable_const.prodMk measurable_id)) (s.limit x)
    ((h.raw_uniform ht hp q).tendsto_at (x,⟨w,hw⟩))

/-- Lemma "estimate". -/
theorem estimate (h : Row s H) (ht : Marginal T I c) (hp : IsClopen P)
    (hB : LowerSemicontinuous (Function.uncurry B))
    (h01 : ∀ a y, B a y ∈ Icc (0 : ℝ) 1) (hmaj : ∀ a, B a ≤ᵐ[ν] H a)
    (q : Selector) :
    TendstoUniformly (fun d (p : Tape × ↥I) => finiteMean s T P H q d p.1 p.2.val)
      (fun p => S s T P H q p.1 p.2.val) atTop ∧
    Continuous (fun p : Tape × ↥I => S s T P H q p.1 p.2.val) ∧
    ∀ x w, w ∈ I → mean q P (fun r => T r w) (s.actual x) B ≤ S s T P H q x w :=
  ⟨h.uniform ht hp q,h.continuous ht hp q,h.lower ht hp hB h01 hmaj q⟩

end FirstJump.Estimates
