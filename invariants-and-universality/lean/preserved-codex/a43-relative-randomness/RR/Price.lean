import RR.Route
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

def viewAt (k : Tape → ℕ → ℕ) (n : ℕ) (v : Tape) :=
  ((split v).1,Separation.overwrite n (tape k (split v).1,(split v).2))
def paid (A : Record) (k : Tape → ℕ → ℕ) (m n : ℕ) :=
  viewAt k n ⁻¹' Universal.joint A m

def price (A : Record) (k : Tape → ℕ → ℕ) (m n : ℕ) :=
  fairHaar.real (paid A k m n)
def pay (A : Record) (k : Tape → ℕ → ℕ) (m n : ℕ) :=
  (paid A k m n).indicator (fun _ => (1:ℝ))
def gain (A : Record) (k : Tape → ℕ → ℕ) (m n : ℕ) (v : Tape) :=
  2 * pay A k m (n+1) v - pay A k m n v - pay A k m n (Fourier.flip (2*n+1) v)

def prefixBit (k : Tape → ℕ → ℕ) (n : ℕ) (r : Tape) (b : Bool) : Tape :=
  fun i => if i = n then b else tape k r i
def quote (A : Record) (k : Tape → ℕ → ℕ) (m n : ℕ) (r η : Tape) (b : Bool) :=
  (Universal.joint A m).indicator (fun _ => (1:ℝ))
    (r,Separation.overwrite (n+1) (prefixBit k n r b,η))

variable {k : Tape → ℕ → ℕ}
theorem paid_meas (A : Record) (h : Measurable k) (m n : ℕ) : MeasurableSet (paid A k m n) := by
  have b := split_continuous.measurable
  exact (Universal.joint_open A m).measurableSet.preimage (b.fst.prodMk
    ((Separation.overwrite_preserves n).measurable.comp
      (((tape_meas h).comp b.fst).prodMk b.snd)))

theorem pay_int (A : Record) (h : Measurable k) (m n : ℕ) :
    Integrable (pay A k m n) fairHaar :=
  (integrable_const _).indicator (paid_meas A h m n)
theorem pay_eq (A : Record) (h : Measurable k) (m n : ℕ) :
    (∫ v, pay A k m n v ∂fairHaar) = price A k m n := integral_indicator_one (paid_meas A h m n)

theorem swap_preserves (n : ℕ) : MeasurePreserving (Fourier.flip n) fairHaar fairHaar :=
  ⟨(rawXor_translate_cont _).measurable,InvariantsUniversality.JPCube.fairHaar_translate _⟩

theorem gain_int (A : Record) (h : Measurable k) (m n : ℕ) :
    Integrable (gain A k m n) fairHaar ∧ (∫ v, gain A k m n v ∂fairHaar) =
      2 * price A k m (n+1) - 2 * price A k m n := by
  have a := (pay_int A h m (n+1)).const_mul (2:ℝ)
  have b := pay_int A h m n
  have c := (swap_preserves (2*n+1)).integrable_comp_of_integrable b
  refine ⟨(a.sub b).sub c,?_⟩
  have e : (∫ v, pay A k m n (Fourier.flip (2*n+1) v) ∂fairHaar) = price A k m n := by
    rw [← integral_map (swap_preserves (2*n+1)).measurable.aemeasurable
      (f:=pay A k m n) (by rw [(swap_preserves _).map_eq];exact b.aestronglyMeasurable),
      (swap_preserves _).map_eq,pay_eq _ h]
  unfold gain
  rw [integral_sub (f:=fun v => 2 * pay A k m (n+1) v - pay A k m n v)
    (g:=fun v => pay A k m n (Fourier.flip (2*n+1) v)) (a.sub b) c,
    integral_sub a b,integral_const_mul,pay_eq _ h,pay_eq _ h,e]
  ring

theorem pay_quote (A : Record) (k : Tape → ℕ → ℕ) (m n : ℕ) (v : Tape) :
    pay A k m n v = quote A k m n (split v).1 (split v).2 ((split v).2 n) := by
  have e : Separation.overwrite n (tape k (split v).1,(split v).2) =
      Separation.overwrite (n+1) (prefixBit k n (split v).1 ((split v).2 n),(split v).2) := by
    funext i
    by_cases l : i = n
    · subst i; simp [Separation.overwrite,prefixBit]
    simp [Separation.overwrite,prefixBit,l,show i < n+1 ↔ i < n by omega]
  simp only [pay,quote,paid,viewAt,Set.indicator,Set.mem_preimage,e]

theorem pay_next (A : Record) (k : Tape → ℕ → ℕ) (m n : ℕ) (v : Tape) :
    pay A k m (n+1) v =
      quote A k m n (split v).1 (split v).2 (tape k (split v).1 n) := by
  have e : prefixBit k n (split v).1 (tape k (split v).1 n) = tape k (split v).1 := by
    funext i
    by_cases l : i = n <;> simp [prefixBit,l]
  simp only [pay,quote,paid,viewAt,Set.indicator,Set.mem_preimage,e]

theorem swap_quote (A : Record) (k : Tape → ℕ → ℕ) (m n : ℕ) (v : Tape) :
    pay A k m n (Fourier.flip (2*n+1) v) =
      quote A k m n (split v).1 (split v).2 (!(split v).2 n) := by
  have a : (split (Fourier.flip (2*n+1) v)).1 = (split v).1 := by
    funext i; simp [split,Fourier.flip,rawXor,show 2*i ≠ 2*n+1 by omega]
  have b : (split (Fourier.flip (2*n+1) v)).2 n = !(split v).2 n := by
    simp [split,Fourier.flip,rawXor]
  rw [pay_quote,a,b]
  unfold quote
  congr 2
  funext i
  by_cases l : i < n+1
  · simp [Separation.overwrite,l]
  simp [Separation.overwrite,l,split,Fourier.flip,rawXor,show i ≠ n by omega]

theorem balance (A : Record) (k : Tape → ℕ → ℕ) (m n : ℕ) (v : Tape) :
    gain A k m n v = 2 * quote A k m n (split v).1 (split v).2 (tape k (split v).1 n) -
      (quote A k m n (split v).1 (split v).2 false + quote A k m n (split v).1 (split v).2 true) := by
  rw [gain,swap_quote,pay_next,pay_quote]
  cases (split v).2 n <;> simp <;> ring

theorem early (A : Record) (h : Measurable k) (m n : ℕ) :
    price A k m (n+1) ≤ 2 * price A k m n := by
  have l (v : Tape) : gain A k m n v ≤ pay A k m (n+1) v := by
    rw [balance,pay_next]
    have g (b : Bool) : 0 ≤ quote A k m n (split v).1 (split v).2 b := by
      unfold quote
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    cases tape k (split v).1 n <;> linarith [g false,g true]
  have a := integral_mono (gain_int A h m n).1 (pay_int A h m (n+1)) l
  rw [(gain_int A h m n).2,pay_eq _ h] at a
  linarith

end
end RR.Extract
