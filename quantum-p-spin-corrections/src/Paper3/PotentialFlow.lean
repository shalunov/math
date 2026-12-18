module

public import Mathlib.Analysis.Matrix.Normed
public import Paper3.Leading
@[expose] public section

noncomputable section
open MeasureTheory Finset Filter Topology
namespace Paper3.Cut
variable {n : ℕ}
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
def tiltedV (Γ : ℝ) (g : Spin n → ℝ) (y : Spin n) : KernelCol n :=
  fun x t => Real.exp (-t * g x) * exp (op (t • g) (t*Γ)) x y

theorem tilted_derivV (Γ : ℝ) (g : Spin n → ℝ) (y x : Spin n) (s : ℝ) :
    HasDerivAt (tiltedV Γ g y x)
    (∑ i, edge g Γ x i s * tiltedV Γ g y (flip i x) s) s := by
  let A := diagonal g + Γ • transverse n
  have eg (t : ℝ) : op (t • g) (t*Γ) = t • A := by
    unfold op A
    rw [smul_add,smul_smul]
    congr 1
    ext i j
    simp [diagonal_apply]
  let L := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ x y)
  have hd : HasDerivAt (fun t : ℝ => exp (t • A) x y)
      ((A * exp (s • A)) x y) s :=
    (L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' A s))
  unfold tiltedV
  simp only [eg]
  have he := (((hasDerivAt_id' s).neg.mul_const (g x)).exp).mul hd
  convert! he using 1
  let B := exp (s • A)
  have de : (A * B) x y = g x * B x y + Γ * ∑ i, B (flip i x) y := by
    unfold A
    rw [add_mul, Matrix.add_apply, diagonal_mul, smul_mul_assoc, Matrix.smul_apply, hop_mul,smul_eq_mul]
  dsimp only [Pi.neg_apply]
  rw [show (A * exp (s • A)) x y = _ from de]
  have one (i : Fin n) : edge g Γ x i s *
      (Real.exp (-s * g (flip i x)) * B (flip i x) y) =
      Γ * Real.exp (-s * g x) * B (flip i x) y := by
    unfold edge
    rw [← mul_assoc, mul_assoc Γ, ← Real.exp_add]
    congr 3
    ring
  dsimp only [B] at one
  simp_rw [one]
  rw [← mul_sum]
  dsimp only [B]
  ring

theorem tilted_contV (Γ : ℝ) (g : Spin n → ℝ) (y x : Spin n) :
    Continuous (tiltedV Γ g y x) := continuous_iff_continuousAt.mpr fun s =>
  (tilted_derivV Γ g y x s).continuousAt

theorem duhamelV (Γ : ℝ) (g : Spin n → ℝ) (y : Spin n) :
    tiltedV Γ g y = seed y + nextJump g Γ (tiltedV Γ g y) := by
  funext x t
  simp only [Pi.add_apply, nextJump]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => tilted_derivV Γ g y x s)
    ((integrand_cont _ _ _ (tilted_contV Γ g y)).intervalIntegrable _ _)]
  have hz : tiltedV Γ g y x 0 = seed y x t := by
    simp [tiltedV, op, Matrix.one_apply, seed]
  rw [hz]; ring

theorem iter_splitV (Γ : ℝ) (g : Spin n → ℝ) (y : Spin n) (k : ℕ) :
    tiltedV Γ g y = (∑ j ∈ range k, iter g Γ (seed y) j) +
       iter g Γ (tiltedV Γ g y) k := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    have h := congrArg (fun F => iter g Γ F k) (duhamelV Γ g y)
    rw [iter_add (F:=seed y) (fun _ => continuous_const) (next_cont g Γ (tilted_contV Γ g y)),iter_shift] at h
    rw [sum_range_succ, add_assoc, ← h]
    exact ih

theorem ordered_kernelV (g : Spin n → ℝ) {T : ℝ} (hT : 0 ≤ T) (hΓ : 0 ≤ Γ)
    (x y : Spin n) :
    HasSum (loopTerm g Γ T x y) (exp (op (T • g) (T*Γ)) x y) := by
  have hs : HasSum (fun k => iter g Γ (seed y) k x T) (tiltedV Γ g y x T) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => iter_nonneg _ hΓ _ k x hT) _).mpr
    have ht := (tendsto_const_nhds (x := tiltedV Γ g y x T)).sub
      (iter_vanish (V:=g) (Γ:=Γ) (tilted_contV Γ g y) x hT)
    rw [sub_zero] at ht
    refine ht.congr' (Eventually.of_forall fun k => ?_)
    have hk := congrArg (fun F : KernelCol n => F x T) (iter_splitV Γ g y k)
    simp only [Pi.add_apply,Finset.sum_apply] at hk
    exact sub_eq_of_eq_add hk
  have hp := hs.mul_left (Real.exp (T * g x))
  unfold tiltedV at hp
  rw [← mul_assoc, ← Real.exp_add, neg_mul,add_neg_cancel,Real.exp_zero,one_mul] at hp
  exact hp

theorem ordered_traceV (g : Spin n → ℝ) {T : ℝ} (hT : 0 ≤ T) (hΓ : 0 ≤ Γ) :
    HasSum (fun k => (∑ x : Spin n, loopTerm g Γ T x x k) / (2:ℝ)^n)
      (partition T Γ g) := by
  exact (hasSum_sum fun x (_ : x ∈ (univ : Finset (Spin n))) => ordered_kernelV g hT hΓ x x).div_const _

end Paper3.Cut
