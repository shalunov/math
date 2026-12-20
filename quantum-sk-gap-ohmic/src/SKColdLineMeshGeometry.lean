module
public import SKColdPhysicalSummableCover
public import SKColdCurrentOpenMeshCompare

@[expose] public section
noncomputable section
open Finset Set
open scoped Classical ENNReal BigOperators
namespace SKCold.Current

/-- Exact indexing of the true free interval in physicalLineCut by
    an unpinned open mesh, before comparing any Gibbs weights. -/
def lineMeshVertexEquiv (r D : ℕ) : Fin (2*(r*D)+1) ≃ ↥(lineSites r D) where
  toFun i := ⟨(i.val:ℤ)-coverRadius r D,by
    apply Finset.mem_Icc.mpr
    have h : (i.val:ℤ)<(2*(r*D)+1:ℕ) := by exact_mod_cast i.isLt
    have h₀ : (0:ℤ) ≤ (i.val:ℤ) := by positivity
    unfold coverRadius
    push_cast at h
    omega⟩
  invFun z := ⟨(z.val+coverRadius r D).toNat,by
    have hb := Finset.mem_Icc.mp z.property
    have p : 0≤z.val+coverRadius r D := by omega
    have hh : ((z.val+coverRadius r D).toNat:ℤ)=z.val+coverRadius r D := Int.toNat_of_nonneg p
    have h : ((z.val+coverRadius r D).toNat:ℤ)<(2*(r*D)+1:ℕ) := by
      rw [hh]
      unfold coverRadius at *
      push_cast
      omega
    exact_mod_cast h⟩
  left_inv i := by
    apply Fin.ext
    change ((i.val:ℤ)-coverRadius r D+coverRadius r D).toNat=i.val
    rw [sub_add_cancel]
    simp
  right_inv z := by
    apply Subtype.ext
    change ((z.val+coverRadius r D).toNat:ℤ)-coverRadius r D=z.val
    have hb := Finset.mem_Icc.mp z.property
    rw [Int.toNat_of_nonneg (by omega : 0≤z.val+coverRadius r D)]
    omega

theorem lineMeshVertexEquiv_val (r D : ℕ) (i : Fin (2*(r*D)+1)) :
    (lineMeshVertexEquiv r D i).val=(i.val:ℤ)-coverRadius r D := rfl

theorem lineMeshVertexEquiv_symm_val (r D : ℕ) (z : ↥(lineSites r D)) :
    ((lineMeshVertexEquiv r D).symm z).val=(z.val+coverRadius r D).toNat := rfl

theorem lineMesh_vertex_delta (r D : ℕ) (a b : ↥(lineSites r D)) :
    (((lineMeshVertexEquiv r D).symm b).val:ℤ) -
      (((lineMeshVertexEquiv r D).symm a).val:ℤ) = b.val-a.val := by
  have ha := Finset.mem_Icc.mp a.property
  have hb := Finset.mem_Icc.mp b.property
  rw [lineMeshVertexEquiv_symm_val,lineMeshVertexEquiv_symm_val,
    Int.toNat_of_nonneg (by omega : 0≤a.val+coverRadius r D),
    Int.toNat_of_nonneg (by omega : 0≤b.val+coverRadius r D)]
  omega

private theorem lineIndex_components {r D : ℕ} (e : LineIndex (Fin D) r D) :
    (finiteLineDst e).val=(finiteLineSrc e).val+((finiteLineLabels (Fin D) r D e).1.2:ℤ) := rfl

theorem lineMesh_activeLabel_delta {r D : ℕ} (e : LineIndex (Fin D) r D)
    (he : (finiteLineLabels (Fin D) r D e).1.2 =
      physicalDisp ((finiteLineLabels (Fin D) r D e).2:ℕ)) :
    let a := (lineMeshVertexEquiv r D).symm (finiteLineSrc e)
    let b := (lineMeshVertexEquiv r D).symm (finiteLineDst e)
    (b.val:ℤ)-a.val=(physicalDisp ((finiteLineLabels (Fin D) r D e).2:ℕ):ℤ) := by
  dsimp only
  rw [lineMesh_vertex_delta,lineIndex_components,he]
  omega

theorem lineMesh_activeLabel_order {r D : ℕ} (e : LineIndex (Fin D) r D)
    (he : (finiteLineLabels (Fin D) r D e).1.2 =
      physicalDisp ((finiteLineLabels (Fin D) r D e).2:ℕ)) :
    (lineMeshVertexEquiv r D).symm (finiteLineSrc e) <
      (lineMeshVertexEquiv r D).symm (finiteLineDst e) := by
  have p := lineMesh_activeLabel_delta e he
  have hd : 0<(physicalDisp ((finiteLineLabels (Fin D) r D e).2:ℕ):ℤ) := by
    cases h : ((finiteLineLabels (Fin D) r D e).2:ℕ) <;> simp [physicalDisp]
  change ((lineMeshVertexEquiv r D).symm (finiteLineSrc e)).val <
    ((lineMeshVertexEquiv r D).symm (finiteLineDst e)).val
  dsimp only at p
  omega

end SKCold.Current
end
#print axioms SKCold.Current.lineMeshVertexEquiv
#print axioms SKCold.Current.lineMesh_vertex_delta
#print axioms SKCold.Current.lineMesh_activeLabel_delta
#print axioms SKCold.Current.lineMesh_activeLabel_order
