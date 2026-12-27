import IU1077NormalOrigins
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Local bank identifications have already been made within each
face. Keep the exterior separate and always retain a root. -/
abbrev NormalCorner := (Σ u : D.Face, D.LocalVertex u) ⊕ Fin D.perimeter.length ⊕ Unit

def faceTag (u : D.Face) (j : D.LocalCorner u) : D.NormalCorner :=
  .inl ⟨u,D.localClass u j⟩

def exteriorTag (k : Fin D.perimeter.length) : D.NormalCorner := .inr (.inl k)

def rootTag : D.NormalCorner := .inr (.inr ())

def blockEnds : D.BlockIndex → D.NormalCorner × D.NormalCorner
  | .inl ⟨u,j⟩ => (D.faceTag u j,D.faceTag u (D.localNext u j))
  | .inr k => (D.exteriorTag k,D.exteriorTag (cyclicNext k))

def normalBefore (i : D.Occ) := (D.blockEnds (D.blockOrigin i)).1
def normalAfter (i : D.Occ) := (D.blockEnds (D.blockOrigin i)).2

theorem normal_face (u : D.Face) (j : D.LocalCorner u) :
    D.normalBefore (D.localOcc u j) = D.faceTag u j ∧
    D.normalAfter (D.localOcc u j) = D.faceTag u (D.localNext u j) := by
  rw [normalBefore,normalAfter,D.blockOrigin_local]
  exact ⟨rfl,rfl⟩

theorem normal_exterior (k : Fin D.perimeter.length) :
    D.normalBefore (D.site (D.onExterior k)) = D.exteriorTag k ∧
    D.normalAfter (D.site (D.onExterior k)) = D.exteriorTag (cyclicNext k) := by
  rw [normalBefore,normalAfter,onExterior,D.blockOrigin_exterior]
  exact ⟨rfl,rfl⟩

theorem normal_border (k : Fin D.perimeter.length) :
    D.normalBefore (D.site (.inr k)) = D.exteriorTag k.rev ∧
    D.normalAfter (D.site (.inr k)) = D.exteriorTag (cyclicNext k.rev) := by
  simpa only [onExterior,Fin.rev_rev] using D.normal_exterior k.rev

theorem normal_local_join (u : D.Face) {i j : D.LocalCorner u}
    (h : D.LocalJoin u i j) : D.faceTag u i = D.faceTag u j :=
  congrArg (fun q : D.LocalVertex u => (Sum.inl ⟨u,q⟩ : D.NormalCorner)) (Quot.sound h)

theorem normal_stem (u : D.Face) (t : D.Along u) :
    D.normalBefore (D.frontPos u t) = D.normalAfter (D.rearPos u t) ∧
    D.normalAfter (D.frontPos u t) = D.normalBefore (D.rearPos u t) := by
  rw [← D.local_front_pos,← D.local_rear_pos,
    (D.normal_face u _).1,(D.normal_face u _).2,(D.normal_face u _).2,(D.normal_face u _).1]
  exact ⟨D.normal_local_join u (.tail t),D.normal_local_join u (.tip t)⟩

/-- Both directions are literal equalities of tags before the raw quotient. -/
theorem normal_bank {i j : D.Occ} (h : D.bankMate i = some j) :
    D.normalBefore i = D.normalAfter j ∧ D.normalAfter i = D.normalBefore j := by
  obtain ⟨u,t,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (D.bank_some i j).mp h
  · exact D.normal_stem u t
  exact ⟨(D.normal_stem u t).2.symm,(D.normal_stem u t).1.symm⟩

/-- Only the two kinds of block starts and the oriented raw seams.
The exterior constructor requires an actual first occurrence. -/
inductive NormalJoin : D.NormalCorner → D.NormalCorner → Prop
  | face (u : D.Face) : NormalJoin D.rootTag (D.faceTag u 0)
  | exterior (h : 0 < D.perimeter.length) : NormalJoin D.rootTag (D.exteriorTag ⟨0,h⟩)
  | seam (i j : D.Occ) : D.Stroke .raw i j → NormalJoin (D.normalBefore i) (D.normalAfter j)

abbrev NormalQuot := Quot D.NormalJoin

def normalClass : D.NormalCorner → D.NormalQuot := Quot.mk _

theorem normal_raw {i j : D.Occ} (h : D.Stroke .raw i j) :
    D.normalClass (D.normalBefore i) = D.normalClass (D.normalAfter j) ∧
    D.normalClass (D.normalAfter i) = D.normalClass (D.normalBefore j) :=
  ⟨Quot.sound (.seam i j h),(Quot.sound (NormalJoin.seam j i h.symm)).symm⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
