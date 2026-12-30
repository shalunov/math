import FirstJump.Estimates.CodingBridge

/-! Estimates written directly with Coding.vd and Coding.v on a single
interleaved tape. There is no hypothesis on the representative at the limit. -/
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
noncomputable section
namespace FirstJump.Estimates

open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.ClassHitTests (bitCylinder)

def expectation {k : ℕ} (p : Fin k → Bool) (q : Selector) (T : Tape → Tape → Tape)
    (w : Tape) (v : Tape → Tape) (G : Field) : ℝ :=
  (μ.real (bitCylinder p))⁻¹ * ∫ R in bitCylinder p,
    q.A (G (v R)) (MissingMass.split R).1 (T (MissingMass.split R).1 w) ∂μ

theorem expectation_eq {k : ℕ} (p : Fin k → Bool) (q : Selector) (T : Tape → Tape → Tape)
    (w : Tape) (v : Tape → Tape) (G : Field) :
    expectation p q T w v G = tapeMean p q T w (fun a => v (MissingMass.join a)) G := by
  simp only [expectation, tapeMean, MissingMass.join_split]

variable {H : Coding.Field} {s : Coding.Schedule} {B : Field} {n k : ℕ}
  {T : Tape → Tape → Tape} {c : ℝ≥0∞} {I : Set Tape}

theorem coded_estimate (h : Coding.Bounds H) (good : Coding.Good H s)
    (ht : Marginal T I c) (hn : 1 ≤ n) (hB : LowerSemicontinuous (Function.uncurry B))
    (hb : ∀ a y, B a y ∈ Icc (0 : ℝ) 1) (hmaj : ∀ a, ∀ᵐ y ∂ν, B a y ≤ H n a y)
    (p : Fin k → Bool) (q : Selector) :
    TendstoUniformly (fun d (b : Tape × ↥I) =>
      expectation p q T b.2.val (Coding.vd s d b.1) (rep H n))
      (fun b => S (coded s) T (prefixPair p) (rep H n) q b.1 b.2.val) atTop ∧
    Continuous (fun b : Tape × ↥I => S (coded s) T (prefixPair p) (rep H n) q b.1 b.2.val) ∧
    ∀ x w, w ∈ I → expectation p q T w (Coding.v s x) B ≤
      S (coded s) T (prefixPair p) (rep H n) q x w := by
  simp_rw [expectation_eq]
  exact estimate_tape ((coding_rows h good).row n hn) ht hB hb hmaj p q

/-- The estimate is invariant under arbitrary choices of measurable versions
at every depth, including choices that depend on the finite vertex. -/
theorem coded_representatives (h : Coding.Bounds H) (good : Coding.Good H s)
    (ht : Marginal T I c) (hn : 1 ≤ n) (p : Fin k → Bool) (q : Selector)
    (d : ℕ) (x w : Tape) (hw : w ∈ I) {G : Field} (hg : ∀ a, G a =ᵐ[ν] rep H n a) :
    expectation p q T w (Coding.vd s d x) G =
      expectation p q T w (Coding.vd s d x) (rep H n) := by
  have hi := ((coding_rows h good).row n hn).integrable
  have ig (a) : Integrable (G a) ν := (hi a).congr (hg a).symm
  have m := (prefixPair_clopen p).isClosed.measurableSet
  have hf := ht.meas _ hw
  have hl := ht.selected q ⟨w,hw⟩
  have a := level_stage s d
  rw [expectation_eq,expectation_eq,tapeMean_eq,tapeMean_eq]
  exact (mean_eq_conditional m (a.integrable m (ht.cost q) hf hl ig x)).symm.trans
    ((a.representatives hf hl hg x).trans
      (mean_eq_conditional m (a.integrable m (ht.cost q) hf hl hi x)))

end FirstJump.Estimates
