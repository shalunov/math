import IU1077NormalSuccessor
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Direct reading of a literal cyclic position. The unique position
in the empty contour is handled by the terminal branch of cutTag. -/
def normalPos (v : Raw.Position D.ports) : D.NormalQuot := D.normalCut v.val

theorem normalPos_eval {n : ℕ} (h : n ≤ D.ports.length) :
    D.normalPos (Raw.pos D.ports n) = D.normalCut n :=
  Raw.cyclic_eval D.normalCut D.normalCut_wrap h

theorem normalPos_occ (i : D.Occ) :
    D.normalPos (Raw.pos D.ports i.val) = D.normalClass (D.normalBefore i) ∧
    D.normalPos (Raw.pos D.ports (i.val+1)) = D.normalClass (D.normalAfter i) := by
  rw [D.normalPos_eval i.isLt.le,D.normalPos_eval i.isLt]
  exact D.normalCut_ends i

theorem normalPos_empty (h : D.ports = []) (v : Raw.Position D.ports) :
    D.normalPos v = D.normalClass D.rootTag := by
  have hv := Raw.pos_le v
  have hz : v.val = 0 := Nat.eq_zero_of_le_zero (hv.trans (congrArg List.length h).le)
  rw [normalPos,hz,D.normalCut_zero]

theorem normalPos_seam {i j : ℕ} {a : Port f} (s : Raw.At D.ports i a)
    (t : Raw.At D.ports j (mate a)) :
    D.normalPos (Raw.pos D.ports i) = D.normalPos (Raw.pos D.ports (j+1)) ∧
    D.normalPos (Raw.pos D.ports (i+1)) = D.normalPos (Raw.pos D.ports j) := by
  have e : D.Stroke .raw (D.atOccurrence s) (D.atOccurrence t) := by
    change D.port (D.atOccurrence t) = mate (D.port (D.atOccurrence s))
    rw [D.read_occurrence,D.read_occurrence]
  obtain ⟨a₁,a₂⟩ := D.normalPos_occ (D.atOccurrence s)
  obtain ⟨b₁,b₂⟩ := D.normalPos_occ (D.atOccurrence t)
  exact ⟨a₁.trans ((D.normal_raw e).1.trans b₂.symm),
    a₂.trans ((D.normal_raw e).2.trans b₁.symm)⟩

theorem normalPos_sound (v w : Raw.Position D.ports) (h : Raw.Join D.ports v w) :
    D.normalPos v = D.normalPos w := by
  cases h with
  | seam s t => exact (D.normalPos_seam s t).1

def normalRaw : Raw.Vertex D.ports → D.NormalQuot :=
  Quot.lift D.normalPos D.normalPos_sound

theorem normalRaw_corner {n : ℕ} (h : n ≤ D.ports.length) :
    D.normalRaw (Raw.corner D.ports n) = D.normalCut n := D.normalPos_eval h

theorem normalRaw_base {n : ℕ} (h : n ≤ D.faces.length) :
    D.normalRaw (Raw.corner D.ports 0) = D.normalRaw (Raw.corner D.ports (D.offset n)) := by
  rw [D.normalRaw_corner (Nat.zero_le _),D.normalRaw_corner (D.offset_le n h),
    D.normalCut_zero,D.normalCut_offset h]

theorem normalRaw_bank {i j : D.Occ} (e : D.bankMate i = some j) :
    D.normalRaw (Raw.corner D.ports i.val) = D.normalRaw (Raw.corner D.ports (j.val+1)) ∧
    D.normalRaw (Raw.corner D.ports (i.val+1)) = D.normalRaw (Raw.corner D.ports j.val) := by
  rw [D.normalRaw_corner i.isLt.le,D.normalRaw_corner j.isLt,D.normalRaw_corner i.isLt,
    D.normalRaw_corner j.isLt.le,(D.normalCut_ends i).1,(D.normalCut_ends j).2,
    (D.normalCut_ends i).2,(D.normalCut_ends j).1,(D.normal_bank e).1,(D.normal_bank e).2]
  exact ⟨rfl,rfl⟩

theorem normalRaw_sound (v w : Raw.Vertex D.ports) (h : D.Splice v w) :
    D.normalRaw v = D.normalRaw w := by
  cases h with
  | base _ e => exact D.normalRaw_base e
  | stem _ _ e => exact (D.normalRaw_bank e).1

def jointToNormal : D.Joint → D.NormalQuot := Quot.lift D.normalRaw D.normalRaw_sound

theorem jointToNormal_cut {n : ℕ} (h : n ≤ D.ports.length) :
    D.jointToNormal (D.joint n) = D.normalCut n := D.normalRaw_corner h

theorem jointToNormal_root : D.jointToNormal (D.joint 0) = D.normalClass D.rootTag :=
  (D.jointToNormal_cut (Nat.zero_le _)).trans D.normalCut_zero

theorem jointToNormal_ends (i : D.Occ) :
    D.jointToNormal (D.joint i.val) = D.normalClass (D.normalBefore i) ∧
    D.jointToNormal (D.joint (i.val+1)) = D.normalClass (D.normalAfter i) :=
  D.normalPos_occ i

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
