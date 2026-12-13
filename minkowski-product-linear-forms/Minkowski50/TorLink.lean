module

public import Minkowski50.TorAct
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

def Link.left (h : Link A B C W) := h.U.submatrix id Sum.inl
def Link.right (h : Link A B C W) := h.U.submatrix id Sum.inr
lemma Link.partition (h : Link A B C W) : h.left.fromCols h.right = h.U := by
  ext i j; cases j <;> rfl
lemma Link.zl (h : Link A B C W) : Z h.left := h.uni.z.cut _ _
lemma Link.zr (h : Link A B C W) : Z h.right := h.uni.z.cut _ _

def Link.coord (h : Link A B C W) : Tor r × Tor s →+ Tor n :=
  (torHom h.zl).comp (AddMonoidHom.fst _ _) + (torHom h.zr).comp (AddMonoidHom.snd _ _)

lemma Link.coord_apply (h : Link A B C W) (x : Tor r) (y : Tor s) :
    h.coord (x,y) = torMap h.left x + torMap h.right y := rfl

lemma Link.coord_lift (h : Link A B C W) (x : Vec r) (y : Vec s) :
    h.coord (circle x, circle y) = circle (h.U *ᵥ Sum.elim x y) := by
  rw [h.coord_apply,torMap_circle h.zl,torMap_circle h.zr,←circle_add,
    ← Matrix.fromCols_mulVec_sumElim,h.partition]

lemma Link.coord_cont (h : Link A B C W) : Continuous h.coord :=
  ((torMap_cont h.zl).comp continuous_fst).add ((torMap_cont h.zr).comp continuous_snd)

lemma Link.preserves (h : Link A B C W) :
    MeasurePreserving h.coord ((μ r).prod (μ s)) (μ n) := by
  haveI : Measure.IsAddHaarMeasure ((μ r).prod (μ s)) :=
    Measure.prod.instIsAddHaarMeasure (μ r) (μ s)
  apply AddMonoidHom.measurePreserving h.coord_cont _ (by simp)
  intro z
  obtain ⟨x,rfl⟩ := quotient_circle.surjective z
  let y := back h.U *ᵥ x
  refine ⟨(circle (y ∘ Sum.inl),circle (y ∘ Sum.inr)),?_⟩
  rw [h.coord_lift,show Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y by
      ext i; cases i <;> rfl]
  unfold y
  rw [Matrix.mulVec_mulVec,h.uni.rightInv,Matrix.one_mulVec]

lemma Link.avg (h : Link A B C W) {f : Tor n → ℝ} (hf : Continuous f) :
    (∫ z, f z ∂μ n) = ∫ y, ∫ x, f (h.coord (x,y)) ∂μ r ∂μ s := by
  have hm := integral_map (μ:=(μ r).prod (μ s)) h.preserves.measurable.aemeasurable
    hf.aestronglyMeasurable
  rw [h.preserves.map_eq] at hm
  rw [hm]
  exact integral_prod_symm _ ((hf.comp h.coord_cont).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

def Link.mean (h : Link A B C W) (y : Tor s) : ℝ :=
  ∫ x, Q A (h.coord (x,y)) ∂μ r

lemma Link.M_avg (h : Link A B C W) : M A = ∫ y, h.mean y ∂μ s := h.avg (cont_Q _)

end Inhomogeneous.Frame
end
