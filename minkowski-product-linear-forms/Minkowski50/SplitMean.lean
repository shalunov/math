module

public import Minkowski50.TorLink
public import Minkowski50.LinkDual
public import Minkowski50.LinkPack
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

lemma cont_integral_eq {f g : Tor n → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hl : ∀ x, f x ≤ g x)
    (hi : (∫ x, g x ∂μ n) ≤ ∫ x, f x ∂μ n) (x : Tor n) : f x = g x := by
  by_contra h
  have hp : 0 < ∫ x, (g-f) x ∂μ n :=
    (hg.sub hf).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (sub_nonneg.mpr hl) (sub_ne_zero.mpr (Ne.symm h))
  rw [show (fun x => (g-f) x) = (fun x => g x - f x) from rfl,
    integral_sub (tor_integrable hg) (tor_integrable hf)] at hp
  linarith

lemma Q_nonnegative (A : Mat n) (x : Tor n) : 0 ≤ Q A x := q_nonneg _ _

lemma Link.slice_cont (h : Link A B C W) (y : Tor s) :
    Continuous (fun x => Q A (h.coord (x,y))) :=
  (cont_Q A).comp (h.coord_cont.comp (continuous_id.prodMk continuous_const))

lemma Link.mean_cont (h : Link A B C W) : Continuous h.mean := by
  refine continuous_of_dominated (μ:=μ r) (F:=fun y x => Q A (h.coord (x,y)))
    (bound:=fun _ => 3 * M A) (fun y => (h.slice_cont y).aestronglyMeasurable)
    (fun y => ae_of_all _ fun x => ?_) (integrable_const _) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs,abs_of_nonneg (Q_nonnegative _ _)]
    exact Q_le_three_M A _
  · exact (cont_Q A).comp (h.coord_cont.comp (continuous_const.prodMk continuous_id))

def skew (B : Mat r) (W : Matrix (Fin r) (Fin s) ℝ) := B⁻¹ * W

lemma Link.lift_bound (h : Link A B C W) (ha : A.det ≠ 0) (x : Tor r) (y : Vec s) :
    Q A (h.coord (x, circle y)) ≤ Q B (x + circle (skew B W *ᵥ y)) + squared (C *ᵥ y) := by
  obtain ⟨z,hz,hv⟩ := nearest (h.invert ha).1 (x + circle (skew B W *ᵥ y))
  have hf := Q_le_sq A (h.U *ᵥ Sum.elim (z - skew B W *ᵥ y) y)
  rw [← h.coord_lift, circle_sub, hz,add_sub_cancel_right,h.sq,Matrix.mulVec_sub,
    Matrix.mulVec_mulVec _ B,skew, ←Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ (h.invert ha).1),Matrix.one_mul,sub_add_cancel] at hf
  rw [hv]
  exact hf

lemma skew_cont (B : Mat r) (v : Tor r) (b : ℝ) :
    Continuous (fun x : Tor r => Q B (x+v) + b) :=
  ((cont_Q B).comp (continuous_id.add continuous_const)).add continuous_const

lemma skew_mean (B : Mat r) (v : Tor r) (b : ℝ) :
    (∫ x, Q B (x+v) + b ∂μ r) = M B + b := by
  have hi : Integrable (fun x => Q B (x+v)) (μ r) :=
    tor_integrable ((cont_Q B).comp (continuous_id.add continuous_const))
  rw [integral_add hi (integrable_const _), integral_add_right_eq_self, integral_const,
    probReal_univ,one_smul];rfl

lemma Link.mean_bound (h : Link A B C W) (ha : A.det ≠ 0) (y : Tor s) :
    h.mean y ≤ M B + Q C y := by
  obtain ⟨t,rfl,he⟩ := nearest (h.invert ha).2 y
  rw [he,← skew_mean B (circle (skew B W *ᵥ t)) _]
  exact integral_mono (tor_integrable (h.slice_cont _)) (tor_integrable (skew_cont _ _ _))
    (fun x => h.lift_bound ha x t)

lemma M_plus (B : Mat r) (C : Mat s) :
    (∫ y, M B + Q C y ∂μ s) = M B + M C := by
  rw [integral_add (integrable_const _) (Q_integrable C),integral_const,probReal_univ,one_smul]
  rfl

lemma Link.bound (h : Link A B C W) (ha : A.det ≠ 0) : M A ≤ M B + M C := by
  rw [h.M_avg,← M_plus]
  exact integral_mono (tor_integrable h.mean_cont)
    (tor_integrable (continuous_const.add (cont_Q C))) (h.mean_bound ha)

lemma Link.equal_slice (h : Link A B C W) (ha : A.det ≠ 0) (he : M B + M C ≤ M A)
    (x : Tor r) (y : Vec s) (hy : Q C (circle y) = squared (C *ᵥ y)) :
    Q A (h.coord (x,circle y)) = Q B (x+circle (skew B W *ᵥ y)) + squared (C *ᵥ y) := by
  have ht := cont_integral_eq h.mean_cont (continuous_const.add (cont_Q C)) (h.mean_bound ha)
    (by simp only [Pi.add_apply]; rw [M_plus,← h.M_avg];exact he) (circle y)
  refine cont_integral_eq (h.slice_cont _) (skew_cont B _ _) (fun x => h.lift_bound ha x y) ?_ x
  rw [skew_mean,←hy]
  exact ht.symm.le

end Inhomogeneous.Frame
end
