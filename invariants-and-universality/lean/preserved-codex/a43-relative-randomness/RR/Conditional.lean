import RR.Price
open Set MeasureTheory RR.Enum RR.Transport RR.Cube RR.Laws
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor rawXor_translate_cont)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.FiniteHead
open scoped Classical ENNReal
namespace RR.Extract
noncomputable section

def selector (k : Tape → ℕ → ℕ) (n : ℕ) (v : Tape) := k (strip (split v).1 0) n
theorem selector_meas {k : Tape → ℕ → ℕ} (h : Measurable k) (n : ℕ) :
    Measurable (selector k n) := (measurable_pi_apply n).comp (h.comp
  ((strip_preserves 0).measurable.comp split_continuous.measurable.fst))

theorem fixed_prefix (A : Record) (k : Tape → ℕ → ℕ) (m n : ℕ) (v : Tape) (b : Bool) :
    ∃ d < 2^(n+1), ∀ w, quote A k m n (replaceRow n (split v).1 w) (split v).2 b =
      Decor.test (through A n m d) v w := by
  obtain ⟨d,l,u⟩ := bit_cover (prefixBit k n (split v).1 b) (n+1)
  refine ⟨d,l,fun w => ?_⟩
  have e : Separation.overwrite (n+1) (prefixBit k n (replaceRow n (split v).1 w) b,
      (split v).2) = fill n d (split v).2 := by
    funext i
    by_cases t : i < n+1
    · simp only [fill,Separation.overwrite,t,ite_true,u i t,prefixBit]
      by_cases x : i = n
      · simp [x]
      simp only [x,ite_false,past k n _ w i (by omega)]
    simp [fill,Separation.overwrite,t]
  simp only [quote,Decor.test,Set.indicator,route,e]

def score (A : Record) (k : Tape → ℕ → ℕ) (m n d : ℕ) (v : Tape) :=
  Decor.proj (through A n m d) v (selector k n v)

theorem conditional (A : Record) (k : Tape → ℕ → ℕ) (m n : ℕ) (v : Tape) :
    (∫ w, gain A k m n (glue n (v,w)) ∂fairHaar) ≤
      2 * ∑ d ∈ Finset.range (2^(n+1)), |score A k m n d v| := by
  obtain ⟨a,u,e⟩ := fixed_prefix A k m n v false
  obtain ⟨b,t,f⟩ := fixed_prefix A k m n v true
  let i := selector k n v
  have g (w : Tape) : gain A k m n (glue n (v,w)) =
      Decor.test (through A n m a) v w * Fourier.char (Decor.one i) w -
      Decor.test (through A n m b) v w * Fourier.char (Decor.one i) w := by
    rw [balance,glue,split_join,now]
    change 2 * quote _ _ _ _ _ _ (w i) - _ = _
    cases l : w i <;> simp only [e,f,Fourier.char,Decor.one,Finset.prod_singleton,Fourier.bit,
      l,Bool.false_eq_true,ite_false,ite_true] <;> ring
  have h (d : ℕ) : MeasurableSet (through A n m d) := Mass.event_meas events_test _ _
  simp_rw [g]
  rw [integral_sub (Decor.test_char_int (h a) v i) (Decor.test_char_int (h b) v i)]
  let S := ∑ d ∈ Finset.range (2^(n+1)), |score A k m n d v|
  have c (d) (l : d < 2^(n+1)) : |score A k m n d v| ≤ S :=
    Finset.single_le_sum (f:=fun j => |score A k m n j v|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr l)
  change score A k m n a v - score A k m n b v ≤ 2 * S
  linarith [(abs_le.mp (c a u)).2,(abs_le.mp (c b t)).1]

theorem score_int (A : Record) {k : Tape → ℕ → ℕ} (h : Measurable k) (m n d : ℕ) :
    Integrable (fun v => |score A k m n d v|) fairHaar := by
  have g : MeasurableSet (through A n m d) := Mass.event_meas events_test _ _
  apply Fourier.Bound.int (M:=1)
  refine ⟨continuous_abs.measurable.comp (Decor.coeff_meas _ g (selector_meas h n)),
    fun v => ⟨abs_nonneg _,?_⟩⟩
  apply (Decor.abs_proj _ v _ g).trans
  exact (integral_mono (Decor.test_int g v) (integrable_const (1:ℝ))
    (fun w => (Decor.range_test _ v w).2)).trans (by simp)

end
end RR.Extract
