import IU1077BeforeTags
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

variable (u : D.Face)

/-- Tag of a local rank under the original local quotient equivalence. -/
def rankTag (k : D.LocalRank u) : D.NormalCorner := .inl ⟨u,(D.localEquiv u).symm k⟩

def firstSlot (k : D.LocalRank u) : D.Occ := D.localOcc u (D.localRep u k)

def rearSlot (k : D.LocalRank u) (h : 0 < k.val ∧ k.val ≤ D.stemWidth u) : D.Occ :=
  D.localOcc u (D.localRear u ⟨k.val-1,by omega⟩)

theorem firstSlot_read (k : D.LocalRank u) :
    (D.firstSlot u k).val = D.offset u.val + k.val ∧
    D.normalBefore (D.firstSlot u k) = D.rankTag u k :=
  ⟨rfl,(D.normal_face u (D.localRep u k)).1⟩

theorem rearSlot_read (k : D.LocalRank u) (h : 0 < k.val ∧ k.val ≤ D.stemWidth u) :
    let t : D.Along u := ⟨k.val-1,by omega⟩
    D.firstSlot u k = D.localOcc u (D.localNext u (D.localFront u t)) ∧
    D.rearSlot u k h = D.rearPos u t ∧
    (D.rearSlot u k h).val = D.offset u.val + (2 * D.stemWidth u + 3 - k.val) ∧
    D.firstSlot u k < D.rearSlot u k h ∧
    D.normalBefore (D.rearSlot u k h) = D.rankTag u k := by
  intro t
  have hk : D.z u (D.localRear u t) = k := by
    apply Fin.ext
    rw [(D.local_z_rear u t).1]
    exact Nat.sub_add_cancel h.1
  have he : D.firstSlot u k = D.localOcc u (D.localNext u (D.localFront u t)) := by
    unfold firstSlot
    rw [← D.local_rep_rear u t,hk]
  have hp : D.rearSlot u k h = D.rearPos u t := D.local_rear_pos u t
  have hv : (D.rearSlot u k h).val = D.offset u.val + (2 * D.stemWidth u + 3 - k.val) := by
    rw [hp,(D.local_rear_index u t).2]
    dsimp only [t]
    omega
  refine ⟨he,hp,hv,?_,?_⟩
  · rw [Fin.lt_def,hv,(D.firstSlot_read u k).1]
    omega
  apply (D.before_face_iff u ((D.localEquiv u).symm k) _).mpr
  exact ⟨D.localRear u t,rfl,hk.trans ((D.localEquiv u).apply_symm_apply k).symm⟩

/-- Exact arithmetic of the local rank, including the boundary ranks. -/
theorem local_rank_slots (k : D.LocalRank u) (j : D.LocalCorner u) :
    D.z u j = k ↔ j.val = k.val ∨
      (0 < k.val ∧ k.val ≤ D.stemWidth u ∧ j.val = 2*D.stemWidth u+3-k.val) := by
  rw [Fin.ext_iff,D.local_z_value]
  split <;> omega

theorem before_rank_iff (k : D.LocalRank u) (i : D.Occ) :
    D.normalBefore i = D.rankTag u k ↔
    i = D.firstSlot u k ∨ ∃ h : 0 < k.val ∧ k.val ≤ D.stemWidth u, i = D.rearSlot u k h := by
  constructor
  · intro e
    obtain ⟨j,rfl,hj⟩ := (D.before_face_iff u ((D.localEquiv u).symm k) i).mp e
    rw [Equiv.apply_symm_apply] at hj
    rcases (D.local_rank_slots u k j).mp hj with h|⟨h₁,h₂,h₃⟩
    · exact .inl (congrArg (D.localOcc u) (Fin.ext h : j = D.localRep u k))
    refine .inr ⟨⟨h₁,h₂⟩,Fin.ext ?_⟩
    rw [D.local_val,h₃,(D.rearSlot_read u k ⟨h₁,h₂⟩).2.2.1]
  rintro (rfl|⟨h,rfl⟩)
  · exact (D.firstSlot_read u k).2
  exact (D.rearSlot_read u k h).2.2.2.2

theorem second_slot_iff (k : D.LocalRank u) :
    (∃! i : D.Occ, D.normalBefore i = D.rankTag u k ∧ i ≠ D.firstSlot u k) ↔
    0 < k.val ∧ k.val ≤ D.stemWidth u := by
  constructor
  · rintro ⟨i,⟨h,ne⟩,_⟩
    obtain ⟨hk,_⟩ := ((D.before_rank_iff u k i).mp h).resolve_left ne
    exact hk
  intro hk
  have he := D.rearSlot_read u k hk
  refine ⟨D.rearSlot u k hk,⟨he.2.2.2.2,he.2.2.2.1.ne.symm⟩,?_⟩
  rintro i ⟨h,ne⟩
  obtain ⟨_,hi⟩ := ((D.before_rank_iff u k i).mp h).resolve_left ne
  exact hi

theorem two_before_iff (k : D.LocalRank u) :
    (∃ i j : D.Occ, i ≠ j ∧ D.normalBefore i = D.rankTag u k ∧ D.normalBefore j = D.rankTag u k) ↔
      0 < k.val ∧ k.val ≤ D.stemWidth u := by
  constructor
  · rintro ⟨i,j,ne,hi,hj⟩
    rcases (D.before_rank_iff u k i).mp hi with rfl|⟨hk,_⟩
    · exact (((D.before_rank_iff u k j).mp hj).resolve_left ne.symm).choose
    exact hk
  intro h
  obtain ⟨i,⟨hi,ne⟩,_⟩ := (D.second_slot_iff u k).mpr h
  exact ⟨i,_,ne,hi,(D.firstSlot_read u k).2⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
