module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/- R102, chapters/04-sk-marked-pressure-touch-midpoint.tex, lines 125--141, 161--172.
   Algebra and duality ONLY; not a proof of the microscopic variational limit. -/
@[expose] public section
namespace SKPressureContact
open Set
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- D is a tilt center, Q the actual diagonal. -/
theorem square (a : ℝ) (D Q : E) :
    a * ‖Q‖^2 = 2*a*⟪D,Q⟫_ℝ - a*‖D‖^2 + a*‖Q-D‖^2 := by
  rw [norm_sub_sq_real, real_inner_comm Q D]
  ring

/-- The original exponent minus the corrected, centered trial exponent at fixed n. -/
theorem exponent_defect (a n G : ℝ) (K D Q : E) :
    (G + n * (a * ‖Q‖^2 + ⟪K,Q⟫_ℝ)) -
      (G + n * (⟪K+(2*a) • D,Q⟫_ℝ - a*‖D‖^2)) = n*a*‖Q-D‖^2 := by
  rw [inner_add_left, real_inner_smul_left, square a D Q]
  ring

/- The type S below is the effective domain of the conjugate; in particular the use
   of real-valued C : S → ℝ does not assign finite values outside its actual domain. -/
variable (S : Set E) (C : S → ℝ) (F : E → ℝ) (K : E) (a P : ℝ)
def dual (d : S) : ℝ := a*‖(d:E)‖^2 + ⟪K,(d:E)⟫_ℝ - C d
def trial (D : E) : ℝ := F (K+(2*a) • D) - a*‖D‖^2
def marked (x : E) (d : S) : ℝ := ⟪x,(d:E)⟫_ℝ - C d

theorem joint_defect (D : E) (d : S) :
    dual S C K a d - (marked S C (K+(2*a) • D) d - a*‖D‖^2) =
      a*‖(d:E)-D‖^2 := by
  unfold dual marked
  rw [inner_add_left, real_inner_smul_left, square a D (d:E)]
  ring

variable (rep : ∀ x, IsLUB (range (marked S C x)) (F x))
include rep

theorem trial_le (ha : 0 ≤ a) (hp : ∀ d, dual S C K a d ≤ P) (D : E) :
    trial F K a D ≤ P := by
  unfold trial
  apply sub_le_iff_le_add.mpr
  apply (rep _).2
  rintro y ⟨d,rfl⟩
  have h := joint_defect S C K a D d
  have h' := mul_nonneg ha (sq_nonneg (‖(d:E)-D‖))
  linarith [hp d]

theorem dual_le_trial (d : S) : dual S C K a d ≤ trial F K a (d:E) := by
  have h := (rep (K+(2*a) • (d:E))).1 (mem_range_self d)
  have he := joint_defect S C K a (d:E) d
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at he
  unfold trial
  linarith

/-- Equality of the two least upper bounds, including the restriction of trial centers
    to any set A containing the effective domain (for SK, the positive cone). -/
theorem trial_isLUB (ha : 0 ≤ a) (A : Set E) (hS : S ⊆ A)
    (hp : IsLUB (range (dual S C K a)) P) :
    IsLUB (trial F K a '' A) P := by
  constructor
  · rintro y ⟨D,_,rfl⟩
    exact trial_le S C F K a P rep ha (fun d => hp.1 (mem_range_self d)) D
  · intro b hb
    apply hp.2
    rintro y ⟨d,rfl⟩
    exact (dual_le_trial S C F K a rep d).trans (hb ⟨(d:E),hS d.property,rfl⟩)

omit rep in
/-- Defect splitting: the dual objective shortfall is precisely the sum of the
    trial-pressure shortfall and the nonnegative Fenchel gap. -/
theorem gap_split (d : S) :
    P - dual S C K a d = (P-trial F K a (d:E)) +
    (F (K+(2*a) • (d:E)) + C d - ⟪K+(2*a) • (d:E),(d:E)⟫_ℝ) := by
  have he := joint_defect S C K a (d:E) d
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at he
  unfold marked at he
  unfold trial
  linarith

theorem touch (ha : 0 ≤ a) (hp : ∀ d, dual S C K a d ≤ P)
    (ρ : S) (hρ : dual S C K a ρ = P) :
    trial F K a (ρ:E) = P ∧
    F (K+(2*a) • (ρ:E)) + C ρ = ⟪K+(2*a) • (ρ:E),(ρ:E)⟫_ℝ := by
  have hl := dual_le_trial S C F K a rep ρ
  have hu := trial_le S C F K a P rep ha hp (ρ:E)
  have he := gap_split S C F K a P ρ
  constructor <;> linarith

/-- Gateaux differentiability is enough. No Frechet differentiability or uniqueness
    of the physical maximizer is used. -/
theorem gateaux_of_contact (x : E) (ρ : S) (g : E)
    (hg : ∀ v, HasDerivAt (fun t : ℝ => F (x + t • v)) ⟪v,g⟫_ℝ 0)
    (hcontact : F x + C ρ = ⟪x,(ρ:E)⟫_ℝ) : g = (ρ:E) := by
  apply ext_inner_left ℝ
  intro v
  let f := fun t : ℝ => F (x + t • v) - t * ⟪v,(ρ:E)⟫_ℝ
  have hm : IsLocalMin f 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have h := (rep (x+t • v)).1 (mem_range_self ρ)
    unfold marked at h
    rw [inner_add_left, real_inner_smul_left] at h
    change f 0 ≤ f t
    simp only [f, zero_smul, add_zero, zero_mul, sub_zero]
    linarith
  have hd : HasDerivAt f (⟪v,g⟫_ℝ - ⟪v,(ρ:E)⟫_ℝ) 0 := by
    convert (hg v).sub ((hasDerivAt_id (0:ℝ)).mul_const ⟪v,(ρ:E)⟫_ℝ) using 1 <;> first | rfl | simp
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero hd)

end
end SKPressureContact
end
#check SKPressureContact.square
#print axioms SKPressureContact.square
#check SKPressureContact.exponent_defect
#print axioms SKPressureContact.exponent_defect
#check SKPressureContact.joint_defect
#print axioms SKPressureContact.joint_defect
#check SKPressureContact.trial_le
#print axioms SKPressureContact.trial_le
#check SKPressureContact.dual_le_trial
#print axioms SKPressureContact.dual_le_trial
#check SKPressureContact.trial_isLUB
#print axioms SKPressureContact.trial_isLUB
#check SKPressureContact.gap_split
#print axioms SKPressureContact.gap_split
#check SKPressureContact.touch
#print axioms SKPressureContact.touch
#check SKPressureContact.gateaux_of_contact
#print axioms SKPressureContact.gateaux_of_contact
