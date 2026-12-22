module
public import StrictResidualPoints15
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Return14
variable {a n:ℕ}
def residualVars (Y:Set (Vec (a+n))) (i:Fin n) := variableAt Y (i.natAdd a)

theorem coordinatePull_vars (B:Set (Vec a)) (Y:Set (Vec (a+n))) (dom:ProjectsTo B Y) (i:Fin a) :
    coordinatePull B Y dom (variableAt B i)=variableAt Y (i.castAdd n) := aeval_X _ _

theorem residual_generates (B:Set (Vec a)) (Y:Set (Vec (a+n))) (dom:ProjectsTo B Y) :
    letI : Algebra (CoordRing B) (CoordRing Y):=(coordinatePull B Y dom).toRingHom.toAlgebra
    adjoin (CoordRing B) (range (residualVars Y))=⊤ := by
  let R:=CoordRing B
  let S:=CoordRing Y
  let f:=coordinatePull B Y dom
  letI : Algebra R S:=f.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R S:=IsScalarTower.of_algebraMap_eq fun t=>(f.commutes t).symm
  let M:=adjoin R (range (residualVars Y))
  have span:adjoin ℂ (range (variableAt Y))≤M.restrictScalars ℂ := by
    apply adjoin_le
    rintro _ ⟨i,rfl⟩
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · change variableAt Y (j.castAdd n)∈M
      rw [←coordinatePull_vars B Y dom]
      exact M.algebraMap_mem _
    · change residualVars Y j∈M
      exact Algebra.subset_adjoin (R:=R) (A:=S) (s:=range (residualVars Y)) (mem_range_self j)
  rw [variableAt_spans] at span
  exact top_unique (fun x _=>span trivial)

theorem actual_relative_image (B:Set (Vec a)) (Y:Set (Vec (a+n))) (dom:ProjectsTo B Y) (pr:ClosedPrime Y)
    (τ:CoordRing B→ₐ[ℂ]ℂ) :
    letI : Algebra (CoordRing B) (CoordRing Y):=(coordinatePull B Y dom).toRingHom.toAlgebra
    letI : IsScalarTower ℂ (CoordRing B) (CoordRing Y):=IsScalarTower.of_algebraMap_eq (fun t=>((coordinatePull B Y dom).commutes t).symm)
    relativeImage τ (residualVars Y)=baseFibre Y (baseSlot B τ) := by
  letI : Algebra (CoordRing B) (CoordRing Y):=(coordinatePull B Y dom).toRingHom.toAlgebra
  letI : IsScalarTower ℂ (CoordRing B) (CoordRing Y):=IsScalarTower.of_algebraMap_eq (fun t=>((coordinatePull B Y dom).commutes t).symm)
  ext y
  constructor
  · rintro ⟨ω,over,rfl⟩
    have mem:=coord_place_actual Y pr ω
    change Fin.append _ _∈Y
    convert! mem using 1
    funext i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · rw [Fin.append_left,←coordinatePull_vars B Y dom]
      exact (DFunLike.congr_fun over (variableAt B j)).symm
    · rw [Fin.append_right];rfl
  · intro hy
    let ω:=atPoint Y (Fin.append (baseSlot B τ) y) hy
    refine ⟨ω,baseSlot_injective B (funext (fun j=>?_)),funext (fun i=>?_)⟩
    · change ω (coordinatePull B Y dom (variableAt B j))=baseSlot B τ j
      rw [coordinatePull_vars]; exact (atPoint_var _ _ _ _).trans (Fin.append_left _ _ _)
    · exact (atPoint_var _ _ _ _).trans (Fin.append_right _ _ _)
end EAC.ResultI.Return14
end
