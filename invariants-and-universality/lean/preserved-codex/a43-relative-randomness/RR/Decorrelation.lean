import RR.Projection
open RR.Enum RR.Mass RR.Transport
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open Set Filter MeasureTheory RR.Fetch RR.Laws RR.Cube RR.Fourier
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor)
open scoped Classical ENNReal
namespace RR.Decor
noncomputable section

theorem decay {x : ℝ} {N : ℕ} (n : 0 < N) (h : x^2 < budget (N*N)) :
    x ≤ 1/(N:ℝ) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast n
  unfold budget at h
  push_cast at h
  rw [lt_div_iff₀ (by positivity)] at h
  rw [le_div_iff₀ hN]
  have t : (x * (N:ℝ))^2 < 1 := by
    rw [mul_pow,pow_two (N:ℝ)]
    nlinarith [sq_nonneg x]
  nlinarith

/-- Conditional Walsh decorrelation. The program giving all radii is fixed
before the measurable selector. Its input contains no sampled tape. -/
theorem decorrelation (q : ℕ → Point) {b : Tape} {a z : Point} {μ : ℕ → Law}
    (p : Prepared b (fun _ => True) (law q) a z μ)
    {P : Record → ℕ → Prop} (h : Test P) {K N : ℕ → ℕ}
    (u : Num K) (t : Num N) (n : ∀ i, 0 < N i) :
    ∃ δ : ℕ → ℝ, Reduces (realCuts δ) (cuts z) ∧
      ∀ i, 0 < δ i ∧ δ i ≤ 1 ∧ ∀ j ≤ K i, ∀ k : Tape → ℕ, Measurable k →
        (∀ᵐ v ∂fairHaar, distance z (q (k v)) ≤ δ i) →
        (∫ v, |proj (event P (cuts a) j) v (k v)| ∂fairHaar) ≤ 2/(N i:ℝ) := by
  obtain ⟨e,r,g⟩ := chosen h
  let V := fun i => N i*N i
  have d : Num V := fun O => product (t O) (t O)
  refine ⟨_,radii_read r u t d p,fun i => ⟨(p.bounds _ _).1,(p.bounds _ _).2.1,?_⟩⟩
  intro j l k m y
  obtain ⟨D,x,w,c⟩ := g p (K i) (N i) (V i) j l (n i)
  have v := decay (n i) ((small_closed q D m (ball z _) y).trans_lt c)
  apply (transfer (event_meas h _ _) x m).trans
  exact (add_le_add v w).trans (by rw [← add_div];norm_num)

end
end RR.Decor
