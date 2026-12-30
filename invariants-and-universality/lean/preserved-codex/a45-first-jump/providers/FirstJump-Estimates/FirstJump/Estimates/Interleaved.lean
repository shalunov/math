import FirstJump.Estimates.Nested
import PrintedRawMissingFairSplit841

/-! The literal single-tape version of the two estimates, using the
published fair split and interleaving. A prefix has strictly positive mass. -/
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
noncomputable section
namespace FirstJump.Estimates

open InvariantsUniversality.Chapter8.ClassHitTests (bitCylinder bitCylinder_isClopen
  originalFairPrefix844)
open InvariantsUniversality.Chapter8.MissingMass (splitHomeomorph split_measurePreserving
  join_continuous join_split)
open InvariantsUniversality.Chapter8

def prefixPair {k : ℕ} (p : Fin k → Bool) : Set Pair :=
  MissingMass.join ⁻¹' bitCylinder p

theorem prefixPair_clopen {k : ℕ} (p : Fin k → Bool) : IsClopen (prefixPair p) :=
  (bitCylinder_isClopen p).preimage join_continuous

theorem pull_prefix {k : ℕ} (p : Fin k → Bool) :
    MissingMass.split ⁻¹' prefixPair p = bitCylinder p := by
  ext R
  simp [prefixPair,join_split]

theorem prefixPair_mass {k : ℕ} (p : Fin k → Bool) :
    ν.real (prefixPair p) = μ.real (bitCylinder p) := by
  have eq := split_measurePreserving.measureReal_preimage
    (prefixPair_clopen p).isClosed.measurableSet.nullMeasurableSet
  rw [pull_prefix] at eq
  exact eq.symm

theorem prefixPair_pos {k : ℕ} (p : Fin k → Bool) : 0 < ν.real (prefixPair p) := by
  rw [prefixPair_mass, Measure.real, bitCylinder, originalFairPrefix844]
  simp

def tapeMean {k : ℕ} (p : Fin k → Bool) (q : Selector) (T : Tape → Tape → Tape)
    (w : Tape) (v : Pair → Tape) (H : Field) : ℝ :=
  (μ.real (bitCylinder p))⁻¹ * ∫ R in bitCylinder p,
    q.A (H (v (MissingMass.split R))) (MissingMass.split R).1
      (T (MissingMass.split R).1 w) ∂μ

theorem tapeMean_eq {k : ℕ} (p : Fin k → Bool) (q : Selector) (T : Tape → Tape → Tape)
    (w : Tape) (v : Pair → Tape) (H : Field) :
    tapeMean p q T w v H = conditional q (prefixPair p) (fun r => T r w) v H := by
  have eq := split_measurePreserving.setIntegral_preimage_emb splitHomeomorph.measurableEmbedding
    (fun a => q.A (H (v a)) a.1 (T a.1 w)) (prefixPair p)
  rw [pull_prefix] at eq
  rw [conditional,prefixPair_mass]
  exact congrArg ((μ.real (bitCylinder p))⁻¹ * ·) eq

variable {s : Schedule} {T : Tape → Tape → Tape} {I : Set Tape}
  {c A : ℝ≥0∞} {w z : Tape} {k : ℕ}

theorem estimate_tape {H B : Field} (h : Row s H) (ht : Marginal T I c)
    (hB : LowerSemicontinuous (Function.uncurry B)) (h01 : ∀ a y, B a y ∈ Icc (0 : ℝ) 1)
    (hmaj : ∀ a, B a ≤ᵐ[ν] H a) (p : Fin k → Bool) (q : Selector) :
    TendstoUniformly (fun d (b : Tape × ↥I) => tapeMean p q T b.2.val (s.v d b.1) H)
      (fun b => S s T (prefixPair p) H q b.1 b.2.val) atTop ∧
    Continuous (fun b : Tape × ↥I => S s T (prefixPair p) H q b.1 b.2.val) ∧
    ∀ x w, w ∈ I → tapeMean p q T w (s.actual x) B ≤ S s T (prefixPair p) H q x w := by
  have hp := prefixPair_clopen p
  refine ⟨?_,h.continuous ht hp q,?_⟩
  · have eq : (fun d (b : Tape × ↥I) => tapeMean p q T b.2.val (s.v d b.1) H) =
        fun d b => finiteMean s T (prefixPair p) H q d b.1 b.2.val := by
      funext d b
      rw [tapeMean_eq,finiteMean_eq h ht hp q d _ _ b.2.property]
    rw [eq]
    exact h.uniform ht hp q
  · intro x w hw
    rw [tapeMean_eq]
    exact conditional_lower h ht hp hB h01 hmaj q x w hw

theorem separate_tape {H : ℕ → Field} (h : Rows s H)
    (ht : Marginal T I c) (hw : w ∈ I) (hz : z ∈ I)
    (hA : A ≠ ∞) (hj : μ.map (fun r => (T r w, T r z)) ≤ A • ν)
    (p : Fin k → Bool) (x : Tape) :
    Tendsto (fun n => sSup {b : ℝ | ∃ q : Selector, q.Matches T z ∧
      S s T (prefixPair p) (H n) q x w = b}) atTop (𝓝 0) :=
  separate h ht (prefixPair_clopen p) hw hz hA hj x

end FirstJump.Estimates
