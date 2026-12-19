module

public import Paper3.Free
@[expose] public section

noncomputable section
open MeasureTheory Finset NormedSpace
open scoped ENNReal
namespace Paper3

theorem even_exp (t : ℝ) :
    HasSum (fun k : ℕ => t^(2*k) / (Nat.factorial (2*k):ℝ)) (Real.cosh t) := by
  let f (m : ℕ) := (t^m / (m.factorial:ℝ) + (-t)^m / (m.factorial:ℝ)) / 2
  have hs (x : ℝ) : HasSum (fun m : ℕ => x^m / (m.factorial:ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [smul_eq_mul,div_eq_mul_inv,mul_comm] using exp_series_hasSum_exp' (𝕂:=ℝ) x
  have ha : HasSum f (Real.cosh t) := by
    rw [Real.cosh_eq]; exact ((hs t).add (hs (-t))).div_const 2
  have h : Summable (fun k : ℕ => f (2*k)) :=
    ha.summable.comp_injective (i:=fun k => 2*k) (by intro x y h; dsimp at h; omega)
  have he (k : ℕ) : f (2*k) = t^(2*k) / (Nat.factorial (2*k):ℝ) := by
    unfold f; rw [pow_mul (-t),neg_sq,← pow_mul]; ring
  have ho : HasSum (fun k : ℕ => f (2*k+1)) 0 := by
    have hz (k : ℕ) : f (2*k+1) = 0 := by
      unfold f; rw [pow_succ (-t),pow_mul (-t),neg_sq,← pow_mul,pow_succ]; ring
    simp_rw [hz]
    exact hasSum_zero
  have hu := (h.hasSum.even_add_odd (f:=f) ho).unique ha
  rw [add_zero] at hu
  simp_rw [← he]
  exact hu ▸ h.hasSum

/-- Initial bit, half-count, and padded unordered locations. -/
abbrev Loop := Bool × ℕ × (ℕ → ℝ)
def encode (k : ℕ) (b : Bool) (u : Fin (2*k) → ℝ) : Loop :=
  (b,k,fun j => if h : j < 2*k then u ⟨j,h⟩ else 0)
theorem encode_meas (k : ℕ) (b : Bool) : Measurable (encode k b) := by
  apply measurable_const.prodMk
  apply measurable_const.prodMk
  apply measurable_pi_iff.mpr
  intro j
  by_cases hj : j < 2*k
  · simp only [dif_pos hj]; exact measurable_pi_apply _
  · simp only [dif_neg hj]; exact measurable_const

def cube (L : ℝ) (k : ℕ) : Measure (Fin (2*k) → ℝ) :=
  Measure.pi (fun _ => volume.restrict (Set.Icc (0:ℝ) L))

def bare (L Γ : ℝ) : Measure Loop :=
  Measure.sum (fun k : ℕ =>
    ENNReal.ofReal (Γ^(2*k) / (Nat.factorial (2*k):ℝ) / 2) •
    ((cube L k).map (encode k false) + (cube L k).map (encode k true)))

theorem cube_mass {L : ℝ} (hL : 0 ≤ L) (k : ℕ) :
    cube L k Set.univ = ENNReal.ofReal (L^(2*k)) := by
  unfold cube
  rw [Measure.pi_univ]
  simp [Real.volume_Icc,ENNReal.ofReal_pow hL]

theorem bare_mass {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    bare L Γ Set.univ = ENNReal.ofReal (Real.cosh (L*Γ)) := by
  unfold bare
  rw [Measure.sum_apply _ MeasurableSet.univ, ← (even_exp (L*Γ)).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (by intro i; positivity) (even_exp _).summable]
  apply tsum_congr
  intro k
  rw [Measure.smul_apply,Measure.add_apply,Measure.map_apply (encode_meas _ _) MeasurableSet.univ,
    Measure.map_apply (encode_meas _ _) MeasurableSet.univ,Set.preimage_univ,Set.preimage_univ,
    cube_mass hL,smul_eq_mul,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [mul_pow]; ring

variable {n p : ℕ}
def bareN (n : ℕ) (L Γ : ℝ) : Measure (Fin n → Loop) :=
  Measure.pi fun _ => bare L Γ

theorem bareN_mass (n : ℕ) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    bareN n L Γ Set.univ = ENNReal.ofReal (Real.cosh (L*Γ)^n) := by
  have : IsFiniteMeasure (bare L Γ) := ⟨by rw [bare_mass hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  unfold bareN
  rw [Measure.pi_univ]
  simp [bare_mass hL hΓ,ENNReal.ofReal_pow (Real.cosh_pos _).le]

def value (ω : Loop) (t : ℝ) : Bool :=
  xor ω.1 (decide ((∑ j ∈ range (2*ω.2.1), if ω.2.2 j ≤ t then 1 else 0 : ℕ) % 2 = 1))

def state (ω : Fin n → Loop) (t : ℝ) : Spin n := fun i => value (ω i) t
def action (L : ℝ) (g : Couplings n p) (ω : Fin n → Loop) :=
  ∫ t in Set.Icc (0:ℝ) L, U g (state ω t)
def productTrace (L Γ : ℝ) (g : Couplings n p) :=
  ∫ ω, Real.exp (action L g ω) ∂bareN n L Γ

theorem product_free (n p : ℕ) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    Z L Γ (0 : Couplings n p) = productTrace L Γ (0 : Couplings n p) := by
  rw [Z_free _ _ _ hL]
  simp [productTrace,action,U,Measure.real,bareN_mass _ hL hΓ,ENNReal.toReal_ofReal
    (pow_nonneg (Real.cosh_pos _).le _)]
end Paper3
