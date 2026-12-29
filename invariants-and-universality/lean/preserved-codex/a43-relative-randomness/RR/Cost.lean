import RR.Conditional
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

def cap (n : ℕ) := key n (2*n) (2^(n+1))
def meshSize (n : ℕ) := 2^(3*n+5)
theorem cap_num : Num cap := fun _ =>
  .pair (.pair .id (product (.const 2) .id)) (twoPow (.sum .id (.const 1)))
theorem mesh_num : Num meshSize := fun _ =>
  twoPow (.sum (product (.const 3) .id) (.const 5))
theorem positive (n : ℕ) : 0 < meshSize n := by unfold meshSize; positivity

theorem cap_le {m n d : ℕ} (a : m ≤ 2*n) (b : d < 2^(n+1)) : key n m d ≤ cap n := by
  have t (i : ℕ) : StrictMono (Nat.pair i) := fun _ _ h => Nat.pair_lt_pair_right _ h
  have u : StrictMono (fun j => Nat.pair j (2^(n+1))) := fun _ _ h => Nat.pair_lt_pair_left _ h
  exact (t _ b).le.trans (u.monotone ((t _).monotone a))

theorem amount (n : ℕ) :
    (2:ℝ)^(n+1) * (2/(meshSize n:ℝ)) + width (n+1) ≤ width n := by
  have e : (meshSize n:ℝ) = 2^n * 2^n * 2^n * 32 := by
    unfold meshSize
    rw [show 3*n+5 = n+n+n+5 by omega]
    push_cast
    simp only [pow_add]
    norm_num
  have t : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  rw [e,pow_succ,width,width,pow_succ]
  field_simp
  nlinarith

def Small (A : Record) (k : Tape → ℕ → ℕ) :=
  ∀ m n, m ≤ 2*n → ∀ d < 2^(n+1),
    (∫ v, |score A k m n d v| ∂fairHaar) ≤ 2/(meshSize n:ℝ)

theorem before_sample {b : Tape} {a z : Point} {μ : ℕ → Law}
    (p : Prepared b (fun _ => True) (Decor.law Round.q) a z μ) :
    ∃ (k : Tape → ℕ → ℕ) (H : Record → Record), Measurable k ∧ Operator H ∧ Small (cuts a) k ∧
      ∀ᵐ r ∂fairHaar, H (columns (cuts z) (graph r)) = graph (tape k r) := by
  obtain ⟨δ,d,u⟩ := Decor.decorrelation _ p events_test cap_num mesh_num positive
  obtain ⟨k,F,m,f,l,t⟩ := Round.rounding d (fun i => (u i).1)
  obtain ⟨H,h,v⟩ := read_tape z f t
  exact ⟨k,H,m,h,fun _ n g _ w => (u n).2.2 _ (cap_le g w) _ (selector_meas m n)
    (Filter.Eventually.of_forall fun _ => l _ _),v⟩

theorem step {A : Record} {k : Tape → ℕ → ℕ} (h : Measurable k) (s : Small A k)
    {m n : ℕ} (l : m ≤ 2*n) :
    price A k m (n+1) + width (n+1) ≤ price A k m n + width n := by
  let D := Finset.range (2^(n+1))
  have g := gain_int A h m n
  have a : Integrable (fun p : Tape × Tape => gain A k m n (glue n p))
      (fairHaar.prod fairHaar) := (glue_preserves n).integrable_comp_of_integrable g.1
  have u := integral_mono a.integral_prod_left
    ((integrable_finsetSum D (fun j _ => score_int A h m n j)).const_mul (2:ℝ))
    (conditional A k m n)
  have w : (∫ v, ∫ r, gain A k m n (glue n (v,r)) ∂fairHaar ∂fairHaar) =
      2 * price A k m (n+1) - 2 * price A k m n := by
    rw [← integral_prod _ a,← integral_map (glue_preserves n).measurable.aemeasurable
      (f:=gain A k m n) (by rw [(glue_preserves n).map_eq];exact g.1.aestronglyMeasurable),
      (glue_preserves n).map_eq,g.2]
  rw [w,integral_const_mul,integral_finsetSum D (fun j _ => score_int A h m n j)] at u
  have y : (∑ j ∈ D, ∫ v, |score A k m n j v| ∂fairHaar) ≤ (2:ℝ)^(n+1) * (2/(meshSize n:ℝ)) := by
    apply le_trans (Finset.sum_le_sum (s:=D) (fun j v => s m n l j (Finset.mem_range.mp v)))
    simp [D]
  linarith [amount n]

end
end RR.Extract
