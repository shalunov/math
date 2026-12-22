module
public import StrictModelDirection15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module
namespace EAC.ResultI.StrictCone.Atlas15
variable {M:Type} [TopologicalSpace M] {d:ℕ}

def faceLift (j:Fin (d+1)) : Vec d→L[ℂ] Vec (d+1) :=
  (permCoords (orient j).symm).comp (boundaryInclusion d)
def faceProj (j:Fin (d+1)) : Vec (d+1)→L[ℂ] Vec d :=
  ContinuousLinearMap.pi fun a=>ContinuousLinearMap.proj (R:=ℂ) (orient j a.succ)
@[simp] theorem faceProj_apply (j:Fin (d+1)) (z:Vec (d+1)) : faceProj j z = facePoint j z := rfl

@[simp] theorem faceLift_normal (j:Fin (d+1)) (y:Vec d) : faceLift j y j=0 := by
  change boundaryInclusion d y ((orient j).symm j)=0
  simp [orient]

@[simp] theorem proj_faceLift (j:Fin (d+1)) (y:Vec d) : facePoint j (faceLift j y)=y := by
  ext l; change boundaryInclusion d y ((orient j).symm (orient j l.succ))=y l
  simp

theorem lift_faceProj (j:Fin (d+1)) (z:Vec (d+1)) (hz:z j=0) : faceLift j (facePoint j z)=z := by
  change permCoords _ (boundaryInclusion d _)=_
  rw [oriented_face j z hz,permCoords_rev]

/-- A genuine local closed divisor (not an assumed lower-dimensional
manifold) inherits an open chart to C^d from its defining simple branch
in an ambient chart. The total inverse outside the chart is immaterial. -/
def divisorChart (D:Set M) (b:D) (e:Chart M d) (j:Fin (d+1))
    (eq:∀m∈e.source,m∈D ↔ e m j=0) : OpenPartialHomeomorph D (Vec d) := by
  classical
  let inv (y:Vec d) : D := if h:e.symm (faceLift j y)∈D then ⟨_,h⟩ else b
  let tr := (faceLift j) ⁻¹' e.target
  have win (y:Vec d) (hy:y∈tr) : e.symm (faceLift j y)∈D :=
    (eq _ (e.map_target hy)).2 (by rw [e.right_inv hy,faceLift_normal])
  have val (y:Vec d) (hy:y∈tr) : (inv y).val=e.symm (faceLift j y) := by simp [inv,win y hy]
  refine {
    toFun := fun p=>facePoint j (e p.val)
    invFun := inv
    source := Subtype.val ⁻¹' e.source
    target := tr
    map_source' := ?_
    map_target' := ?_
    left_inv' := ?_
    right_inv' := ?_
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage (faceLift j).continuous }
  · intro p hp;change faceLift j (facePoint j (e p.val))∈e.target
    rw [lift_faceProj j _ ((eq p.val hp).1 p.property)]; exact e.map_source hp
  · intro y hy;change (inv y).val∈e.source;rw [val y hy];exact e.map_target hy
  · intro p hp; apply Subtype.ext
    have z:=lift_faceProj j (e p.val) ((eq p.val hp).1 p.property)
    have h:facePoint j (e p.val)∈tr:=by change faceLift j _∈e.target; rw [z];exact e.map_source hp
    rw [val _ h,z,e.left_inv hp]
  · intro y hy; rw [val y hy,e.right_inv hy,proj_faceLift]
  · exact (faceProj j).continuous.comp_continuousOn (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h=>h))
  · apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply (e.continuousOn_symm.comp (faceLift j).continuous.continuousOn (fun _ h=>h)).congr
    exact fun y hy=>val y hy

@[simp] theorem divisorChart_apply (D:Set M) (b:D) (e:Chart M d) (j:Fin (d+1))
    (eq:∀m∈e.source,m∈D ↔ e m j=0) (p:D) :
    divisorChart D b e j eq p=facePoint j (e p.val) := rfl

theorem divisorChart_inv (D:Set M) (b:D) (e:Chart M d) (j:Fin (d+1))
    (eq:∀m∈e.source,m∈D ↔ e m j=0) {y:Vec d} (hy:faceLift j y∈e.target) :
    ((divisorChart D b e j eq).symm y).val=e.symm (faceLift j y) := by
  have h : e.symm (faceLift j y)∈D := (eq _ (e.map_target hy)).2 (by rw [e.right_inv hy,faceLift_normal])
  classical
  change (if h':e.symm (faceLift j y)∈D then (⟨_,h'⟩:D) else b).val=_
  simp [h]

end EAC.ResultI.StrictCone.Atlas15
end
