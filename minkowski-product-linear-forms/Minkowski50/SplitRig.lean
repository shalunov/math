module

public import Minkowski50.SplitMean
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod
public import Minkowski50.RoundLink

@[expose] public section

open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

variable {A : Mat n} {B : Mat r} {C : Mat s} {W : Matrix (Fin r) (Fin s) ℝ}

open MeasureTheory UnitAddTorus

lemma sq0 : squared (0 : Vec n) = 0 := by simp [squared]

lemma sqNeg (x : Vec n) : squared (-x) = squared x := by simp [squared]

lemma sqScale (d : ℝ) (x : Vec n) : squared (d • x) = d^2 * squared x := by
  simp [squared,Finset.mul_sum,mul_pow]

lemma sqZero {x : Vec n} (h : squared x = 0) : x = 0 := by
  ext i
  have ha := sq_coord x i
  rw [h,Real.sqrt_zero] at ha
  exact abs_nonpos_iff.mp ha

lemma q_zero (ha : A.det ≠ 0) (x : Tor n) : Q A x = 0 ↔ x = 0 := by
  constructor
  · intro h
    obtain ⟨y,rfl,he⟩ := nearest ha x
    have hy := (full_sq _).mpr ha
      ((sqZero (he.symm.trans h)).trans (Matrix.mulVec_zero _).symm)
    rw [hy,zzero.circle_zero]
  · rintro rfl
    exact le_antisymm (by
      have := Q_le_sq A 0
      rwa [zzero.circle_zero, Matrix.mulVec_zero,sq0] at this) (Q_nonnegative _ _)

lemma nearest_half (h : 1 ≤ short A) (x : Vec n) (hx : squared (A *ᵥ x) = 1/4) :
    Q A (circle x) = squared (A *ᵥ x) := by
  refine le_antisymm (Q_le_sq _ _) ?_
  rw [Q_circle]
  apply le_q
  intro z hz
  by_cases hn : z = 0
  · rw [hn,sub_zero]
  have hh := sq_par A (x-z) x
  rw [show x-z-x = -z by abel, Matrix.mulVec_neg,sqNeg] at hh
  linarith [h.trans (short_le A hz hn), sq_nonnegative (A *ᵥ (x-z+x))]

lemma circle_neg (x : Vec n) : circle (-x) = -circle x := by
  have h := circle_sub (0:Vec n) x
  rwa [zero_sub,zzero.circle_zero,zero_sub] at h

lemma Link.skew_short (h : Link A B C W) (ha : A.det ≠ 0) (he : M B + M C ≤ M A)
    (hc : 1 ≤ short C) {v : Vec s} (hv : ZVec v) (hv' : squared (C *ᵥ v)=1) :
    ZVec (skew B W *ᵥ v) := by
  let t := (1/2:ℝ) • v
  have ht : t+t = v := by ext i; simp [t];ring
  have ht' : circle t = circle (-t) := by
    rw [circle_neg,eq_neg_iff_add_eq_zero,←circle_add,ht,hv.circle_zero]
  have hn : squared (C *ᵥ t) = 1/4 := by
    unfold t;rw [Matrix.mulVec_smul,sqScale,hv'];norm_num
  let x := circle (skew B W *ᵥ t)
  have hp := h.equal_slice ha he x t (nearest_half hc _ hn)
  have hm := h.equal_slice ha he x (-t) (nearest_half hc _
    (by rw [Matrix.mulVec_neg,sqNeg,hn]))
  rw [← ht', Matrix.mulVec_neg, circle_neg, ←sub_eq_add_neg, show x - circle (skew B W *ᵥ t) = 0 from sub_self _, Matrix.mulVec_neg, sqNeg] at hm
  have hh : Q B (x+x) = 0 := by
    have h0 := (q_zero (h.invert ha).1 0).mpr rfl
    change _ = Q B (x+x) + _ at hp
    linarith
  have hk := (q_zero (h.invert ha).1 _).mp hh
  unfold x at hk
  rw [←circle_add, ← Matrix.mulVec_add,ht] at hk
  simpa using circle_ker (hk.trans zzero.circle_zero.symm)

end Inhomogeneous.Frame
end
