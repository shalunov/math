module

public import Motion
public import Flat
public import Moments
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Finite-difference cut comparison. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section

namespace CutBridge
open Finset
variable {V : Type*} [AddCommGroup V]


lemma sweeps_inflate (l : List V) (F : Family V) :
    sweeps l (inflate F) = inflate (sweeps l F) := by
  induction l generalizing F with
  | nil => rfl
  | cons u l ih =>
    have h : walk u (inflate F) = inflate (walk u F) := by
      funext m x
      simp only [walk_eval, inflate]
      ring
    rw [sweeps_cons, h, ih, sweeps_cons]

lemma scaled_error {F : Family V} (hf : Flat F) (g : List V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m l x, |sweeps l (regularize g F) m x -
      ((m:ℝ)+1)^2 * sweeps l F m x| ≤ C*((m:ℝ)+1)^3 := by
  obtain ⟨C,hC,h⟩ := (cloud_error (cloud_flat hf g) g).trans (cloud_error hf g)
  refine ⟨C,hC,?_⟩
  intro m l x
  unfold regularize
  rw [sweeps_inflate, inflate, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have h₁ := sweeps_mono (F := cloud g (cloud g F)) (G := F) (m := m) (c := C*((m:ℝ)+1)) l
    (fun y => by linarith [(abs_le.mp (h m y)).2]) x
  have h₂ := sweeps_mono (F := F) (G := cloud g (cloud g F)) (m := m) (c := C*((m:ℝ)+1)) l
    (fun y => by linarith [(abs_le.mp (h m y)).1]) x
  apply le_trans (b := ((m:ℝ)+1)^2 * (C*((m:ℝ)+1)))
  · exact mul_le_mul_of_nonneg_left (abs_le.mpr (by constructor <;> linarith)) (sq_nonneg _)
  · exact le_of_eq (by ring)

lemma drift_limit {a b C : ℝ}
    (h : ∀ k : ℕ, 0 < k → (k:ℝ)^4 * a * drift (k^6) ≤
      (k:ℝ)^4 * b * drift (k^6) + C * (k:ℝ)^6) : a ≤ b := by
  by_contra! hne
  have hp : 0 < a-b := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (8*C/(a-b))
  let k := n+1
  have hk : 0 < k := Nat.succ_pos _
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hi : 8*C < (k:ℝ)*(a-b) := by
    apply (div_lt_iff₀ hp).mp; unfold k; rw [Nat.cast_succ]; linarith
  have hl := mul_lt_mul_of_pos_right hi (pow_pos hk' 6)
  have hr := mul_le_mul_of_nonneg_right (drift_lower hk)
    (show 0 ≤ (k:ℝ)^4 * (a-b) by positivity)
  linarith [h k hk]

theorem remove_smoothing {F : Family V} (hf : Flat F) (g : List V) {l z : List V}
    {c a b : ℝ}
    (h : ∀ m x, sweeps z (regularize g F) m x ≤ sweeps l (regularize g F) m x + c)
    (lower : ∀ T m, a * drift T ≤ sweeps (reps z T) F m 0)
    (upper : ∀ T m, sweeps (reps l T) F m 0 ≤ b * drift T) : a ≤ b := by
  obtain ⟨C,_,err⟩ := scaled_error hf g
  apply drift_limit (C := 2*C+c)
  intro k hk
  let m := k^2 - 1
  have eq : (m:ℝ)+1 = (k:ℝ)^2 := by
    have hh : m + 1 = k^2 := Nat.sub_add_cancel (show 0 < k^2 by positivity)
    exact_mod_cast hh
  have h₁ := (abs_le.mp (err m (reps z (k^6)) 0)).1
  have h₂ := (abs_le.mp (err m (reps l (k^6)) 0)).2
  rw [eq] at h₁ h₂
  have h₃ := reps_mono h (k^6) m 0
  rw [Nat.cast_pow] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (lower (k^6) m) (show 0 ≤ (k:ℝ)^4 by positivity)
  have h₅ := mul_le_mul_of_nonneg_left (upper (k^6) m) (show 0 ≤ (k:ℝ)^4 by positivity)
  linarith only [h₁,h₂,h₃,h₄,h₅]

end CutBridge
