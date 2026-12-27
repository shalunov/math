import IU1077NormalForward
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Distinguished locations at which a pass between blocks is possible. -/
inductive IsBlockStart : D.NormalCorner → Prop
  | root : IsBlockStart D.rootTag
  | face (u : D.Face) : IsBlockStart (D.faceTag u 0)
  | exterior (h : 0 < D.perimeter.length) : IsBlockStart (D.exteriorTag ⟨0,h⟩)

theorem normalClass_start {v : D.NormalCorner} (h : D.IsBlockStart v) :
    D.normalClass v = D.normalClass D.rootTag := by
  cases h with
  | root => rfl
  | face u => exact (Quot.sound (NormalJoin.face u)).symm
  | exterior hp => exact (Quot.sound (NormalJoin.exterior hp)).symm

/-- At a genuine occurrence use its own before tag. At the terminal
cut use the separate root tag, including when no port exists. -/
def cutTag (n : ℕ) : D.NormalCorner :=
  if h : n < D.ports.length then D.normalBefore ⟨n,h⟩ else D.rootTag

theorem cutTag_end : D.cutTag D.ports.length = D.rootTag := by
  rw [cutTag,dite_eq_right (lt_irrefl _)]

theorem cutTag_occ (i : D.Occ) : D.cutTag i.val = D.normalBefore i := by
  rw [cutTag,dite_eq_left i.isLt]

theorem cutTag_face (u : D.Face) (j : D.LocalCorner u) :
    D.cutTag (D.offset u.val+j.val) = D.faceTag u j :=
  (D.cutTag_occ (D.localOcc u j)).trans (D.normal_face u j).1

theorem cutTag_exterior (k : Fin D.perimeter.length) :
    D.cutTag (D.offset D.faces.length+k.val) = D.exteriorTag k := by
  rw [← (D.joint_exterior_site k).2.1,D.cutTag_occ,(D.normal_exterior k).1]

theorem cutTag_exterior_start (h : 0 < D.perimeter.length) :
    D.cutTag (D.offset D.faces.length) = D.exteriorTag ⟨0,h⟩ :=
  D.cutTag_exterior ⟨0,h⟩

theorem cutTag_no_exterior (h : D.perimeter.length = 0) :
    D.cutTag (D.offset D.faces.length) = D.rootTag := by
  rw [(D.joint_exterior_empty h).2.1,D.cutTag_end]

theorem cutTag_offset {n : ℕ} (h : n ≤ D.faces.length) :
    D.IsBlockStart (D.cutTag (D.offset n)) := by
  rcases h.eq_or_lt with rfl|lt
  · by_cases hp : 0 < D.perimeter.length
    · rw [D.cutTag_exterior_start hp]
      exact .exterior hp
    rw [D.cutTag_no_exterior (Nat.eq_zero_of_not_pos hp)]
    exact .root
  let u : D.Face := ⟨n,lt⟩
  have e : D.cutTag (D.offset n) = D.faceTag u 0 := D.cutTag_face u 0
  rw [e]
  exact .face u

theorem cutTag_zero : D.IsBlockStart (D.cutTag 0) := by
  have h := D.cutTag_offset (Nat.zero_le _)
  simpa [offset] using h

def normalCut (n : ℕ) := D.normalClass (D.cutTag n)

theorem normalCut_zero : D.normalCut 0 = D.normalClass D.rootTag :=
  D.normalClass_start D.cutTag_zero

theorem normalCut_offset {n : ℕ} (h : n ≤ D.faces.length) :
    D.normalCut (D.offset n) = D.normalClass D.rootTag :=
  D.normalClass_start (D.cutTag_offset h)

theorem normalCut_wrap : D.normalCut D.ports.length = D.normalCut 0 := by
  rw [D.normalCut_zero,normalCut,D.cutTag_end]

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
