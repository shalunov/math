module

public import FiniteFourier
public import Scouting
public import Connectivity
public import SpectralCut

/-! Spectral cuts and subspace displacement. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section

namespace Spectral
open Finset Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (S : Submodule K V)

open CutBridge
variable {H θ : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] [DecidableEq K]
    [Fintype θ] [Nonempty θ]

lemma sum_bound {α : Type*} (f : α → ℝ) (l : List α) {c : ℝ} (h : ∀ a, f a ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    linarith [h a]

lemma lift_scout {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Finset ι → ℝ}
    (hf : Connectivity f) (L : ℕ) (hL : 0 < L)
    (hc : (Fintype.card ι:ℝ)^2 ≤ Real.exp ((L:ℝ)/36)) (t : θ → Finset ι)
    (hr : Reliable t) {c : ℝ} (hu : ∀ a, f (t a) ≤ c) (B : Finset ι) :
    f B ≤ 3 * Real.sqrt L * c := by
  obtain ⟨l,hl,hh⟩ := scouting hr L hc
  have hv : 0 < Real.sqrt L := Real.sqrt_pos.2 (by positivity)
  have h := compare_cuts hf (l.map t) B (q:=(L:ℝ)/9) (by positivity) (by
    intro i j hij
    apply le_trans _ (hh i j hij)
    refine mul_le_of_le_one_right (by positivity) ?_
    by_cases hi : i ∈ B <;> by_cases hj : j ∈ B <;> norm_num [sep,ori,hi,hj])
  rw [Real.sqrt_div (by positivity),show Real.sqrt 9 = 3 by rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)],List.map_map] at h
  have hb := h.trans (sum_bound (f ∘ t) l hu)
  rw [hl] at hb
  apply le_of_mul_le_mul_left _ hv
  calc
    _ ≤ 3 * (L : ℝ) * c := by linarith
    _ = _ := by nlinarith [congrArg (fun x => 3*x*c) (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) L))]

theorem scouted_loss (χ : Pairing H K) (U : Motion H K V)
    {p : ℕ} (hp : p = 2 ∨ p = 3) (hch : (p : K) ≠ 0)
    (z : K) (hz : z ^ p = 1) (hne : z ≠ 1) (hroot : ∀ i b, χ.value i b ^ p = 1)
    {L : ℕ} (hL : 0 < L) (hc : (Fintype.card H:ℝ)^2 ≤ Real.exp ((L:ℝ)/36))
    (test : θ → H) (leaf : θ → K) (hleaf : ∀ a, leaf a ^ p = 1)
    (hr : Reliable (fun a => fibre (fun i => χ.value i (test a)) (leaf a)))
    {Δ : ℝ} (hu : ∀ a, loss S (U.move (test a)).toLinearMap ≤ Δ) (A : H) :
    loss S (U.move A).toLinearMap ≤ 12 * Real.sqrt L * Δ := by
  let E := χ.spectrum U
  have hd : ∀ b, E.Diagonal (U.move b) (fun i => χ.value i b) :=
    fun b i x => χ.diagonal U i b x
  let t : θ → Finset H := fun a => fibre (fun i => χ.value i (test a)) (leaf a)
  have ht : ∀ a, E.cut S (t a) ≤ 2 * Δ := by
    intro a
    exact (E.upper_all S hp hch _ _ (hd (test a)) (fun i => hroot i _) _ (hleaf a)).trans
      (mul_le_mul_of_nonneg_left (hu a) (by norm_num))
  have hb := lift_scout (E.connectivity S) L hL hc t hr ht
  have ha := E.lower_all S hp _ _ (hd A) z hz hne (fun i => hroot i A)
    (M:=3 * Real.sqrt L * (2*Δ)) (fun w _ => hb _)
  linarith

end Spectral
