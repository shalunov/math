module
public import LogLocus
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count

variable {J : Type} {n : ℕ}

def intervalGraph (b : Bool) {B : Type} (V : Set (B → ℂ)) (g : ℝ → B) :=
  Form b ({f : ℝ × B → ℂ | f = (fun p => (p.1 : ℂ)) ∨ ∃ v ∈ V, f = fun p => v p.2})
    (fun p => p.1 ∈ Icc (0:ℝ) 1 ∧ g p.1 = p.2)

/-- Exactly the path properties needed after projecting. Only the first
projection has the semialgebraicity and analyticity requirements. -/
def HasArc [Fintype J] (R : (Fin n → ℝ) → (J → J → ℂ) → Prop) :=
  ∃ r : ℝ → Fin n → ℝ, ∃ u : ℝ → J → J → ℂ,
    (∀ t ∈ Icc (0:ℝ) 1, R (r t) (u t)) ∧
    ContinuousOn (fun t => (r t,u t)) (Icc (0:ℝ) 1) ∧
    intervalGraph true (inputs n J) (fun t => (r t,u t)) ∧
    intervalGraph false {f | ∃ j, f = fun v => (v j : ℂ)} r ∧
    AnalyticOnNhd ℝ r (Ioo (0:ℝ) 1) ∧
    ∃ t ∈ Icc (0:ℝ) 1, u t ≠ u 0

def within (R : (Fin n → ℝ) → (J → J → ℂ) → Prop) (d : ℕ) (T : ℝ) (u : J → J → ℂ) :=
  ∃ z : Fin n → ℤ, (∀ i, |(z i : ℝ)| ≤ T^d) ∧ R (fun i => (z i : ℝ)) u

/-- The integer-projection instance of the path alternative. T is the d-th
root of the height cutoff. This is a proposition, with no proof imported. -/
def ProjectedPath [Fintype J] (R : (Fin n → ℝ) → (J → J → ℂ) → Prop) (d : ℕ) :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset (J → J → ℂ),
    (∀ u ∈ s, within R d T u) → C*T < (s.card:ℝ) → HasArc R

def factor : ℝ := 1 + (1+Real.pi) / (2*Real.pi)

theorem factor_ge : 1 ≤ factor := by
  unfold factor
  exact le_add_of_nonneg_right (by positivity)

theorem height_le {t : ℝ} (ht : 1 ≤ t) {m : ℕ} (hm : 0 < m) :
    height ((t^12)^m) ≤ (factor*t)^(12*m) := by
  have hf := factor_ge
  have h := one_le_pow₀ ht (n := 12*m)
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show factor ≤ factor^(12*m) from le_self_pow₀ hf (by positivity)) (zero_le_one.trans h))
  unfold factor height
  rw [← pow_mul,add_mul,div_mul_eq_mul_div]
  apply le_add_of_nonneg_of_le (by linarith)
  exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)

def Overflow (R : (Fin n → ℝ) → (J → J → ℂ) → Prop) (d : ℕ) :=
  ∀ C : ℝ, 1 ≤ C → ∃ T : ℝ, 1 ≤ T ∧ ∃ s : Finset (J → J → ℂ),
    (∀ u ∈ s, within R d T u) ∧ C*T < (s.card : ℝ)

theorem Overflow.alternative [Fintype J] {R : (Fin n → ℝ) → (J → J → ℂ) → Prop} {d : ℕ}
    (h : Overflow R d) : ¬ ProjectedPath R d ∨ HasArc R := by
  refine or_iff_not_imp_left.mpr fun hp => ?_
  obtain ⟨C,hC,hh⟩ := not_not.mp hp
  obtain ⟨T,hT,s,hs,hgt⟩ := h C hC
  exact hh T hT s hs hgt

variable {K : Type} [Field K] [Algebra ℂ K] {q : (Point n → ℂ) →ₐ[ℂ] K}
    {F : fiberRing q} {E : Set (Point n)} {P : Pattern (ExpIndex n)} {m : ℕ}

theorem Display.overflow (D : Display (q := q) F) (hm : 0 < m) (h : ¬D.Few E P m) :
    Overflow (D.incidence E P) (12*m) := by
  intro C hC
  by_contra! hh
  apply h
  refine ⟨C*factor,one_le_mul_of_one_le_of_one_le hC factor_ge,fun t ht s hs => ?_⟩
  rw [pow_one,mul_assoc]
  apply hh _ (one_le_mul_of_one_le_of_one_le factor_ge ht)
  intro u hu
  obtain ⟨_,z,hz,hr⟩ := hs u hu
  exact ⟨z,fun i => (hz i).trans (height_le ht hm),hr⟩

end EAC.ResultI.Count
end
