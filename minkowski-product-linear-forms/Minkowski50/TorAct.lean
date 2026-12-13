module

public import Minkowski50.StaMin
public import Minkowski50.Nearest
public import Mathlib.Topology.Semicontinuity.Basic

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

open MeasureTheory
variable {A : Mat n}

variable {U : Matrix (Fin n) (Fin r) ℝ}
lemma Z.act {v : Vec r} (h : Z U) (hv : ZVec v) : ZVec (U *ᵥ v) := by
  intro i
  choose a ha using h i
  choose b hb using hv
  exact ⟨∑ j, a j*b j,by simp [Matrix.mulVec,dotProduct,ha,hb]⟩

def torMap (U : Matrix (Fin n) (Fin r) ℝ) (x : Tor r) : Tor n :=
  circle (U *ᵥ (Classical.choose (quotient_circle.surjective x)))

lemma torMap_circle (hu : Z U) (x : Vec r) : torMap U (circle x) = circle (U *ᵥ x) := by
  have hh := Classical.choose_spec (quotient_circle.surjective (circle x))
  have h := (hu.act (circle_ker hh)).circle_zero
  rw [Matrix.mulVec_sub,circle_sub,sub_eq_zero] at h
  exact h

lemma torMap_cont (hu : Z U) : Continuous (torMap U) := by
  apply quotient_circle.isQuotientMap.continuous_iff.mpr
  simpa only [Function.comp_def,id_eq,torMap_circle hu] using
    (quotient_circle (n:=n)).continuous.comp
      ((continuous_const (y:=U)).matrix_mulVec (continuous_id (X:=Vec r)))

def torHom (hu : Z U) : Tor r →+ Tor n where
  toFun := torMap U
  map_zero' := by
    rw [← zzero.circle_zero,torMap_circle hu, Matrix.mulVec_zero, zzero.circle_zero]
  map_add' := by
    intro x y
    obtain ⟨x,rfl⟩ := quotient_circle.surjective x
    obtain ⟨y,rfl⟩ := quotient_circle.surjective y
    rw [←circle_add,torMap_circle hu,Matrix.mulVec_add,circle_add,torMap_circle hu,
      torMap_circle hu]

lemma Uni.preserves (h : Uni U) : MeasurePreserving (torMap U) (μ r) (μ n) := by
  apply AddMonoidHom.measurePreserving (f:=torHom h.z) (torMap_cont h.z) _ (by simp)
  intro y
  obtain ⟨y,rfl⟩ := quotient_circle.surjective y
  refine ⟨circle (back U *ᵥ y),?_⟩
  change torMap U _ = _
  rw [torMap_circle h.z,Matrix.mulVec_mulVec,h.rightInv,Matrix.one_mulVec]

lemma torMap_int (h : Uni U) {f : Tor n → ℝ} (hf : Continuous f) :
    (∫ x, f (torMap U x) ∂μ r) = ∫ y, f y ∂μ n := by
  have hi := integral_map (μ:=μ r) h.preserves.measurable.aemeasurable hf.aestronglyMeasurable
  rw [h.preserves.map_eq] at hi
  exact hi.symm

lemma M_rebase (h : Uni U) (A : Mat n) (B : Mat r)
    (he : (A*U)ᵀ * (A*U) = Bᵀ * B) : M A ≤ M B := by
  rw [M,M, ←torMap_int h (cont_Q A)]
  refine integral_mono (tor_integrable ((cont_Q A).comp (torMap_cont h.z))) (Q_integrable B) ?_
  intro y
  obtain ⟨x,rfl⟩ := quotient_circle.surjective y
  change Q A (torMap U (circle x)) ≤ _
  rw [torMap_circle h.z,Q_circle,Q_circle]
  apply le_q
  intro z hz
  have hl := q_le A (U *ᵥ x) (h.z.act hz)
  rw [←Matrix.mulVec_sub,Matrix.mulVec_mulVec,sq_gram,he,←sq_gram] at hl
  exact hl

end Inhomogeneous.Frame
end
