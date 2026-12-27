import IU1077BeforeRanks
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

variable (u : D.Face)

theorem firstSlot_front (t : D.Along u) :
    D.firstSlot u ⟨t.val,by have := t.isLt; omega⟩ = D.frontPos u t :=
  D.local_front_pos u t

theorem firstSlot_rim (s : Fin 3) :
    D.firstSlot u ⟨D.stemWidth u+s.val,by omega⟩ = D.rimPos u s :=
  D.local_rim_pos u s

theorem before_single (k : D.LocalRank u) (h : k.val = 0 ∨ D.stemWidth u < k.val) (i : D.Occ) :
    D.normalBefore i = D.rankTag u k ↔ i = D.firstSlot u k := by
  rw [D.before_rank_iff]
  exact or_iff_left (by rintro ⟨hk,_⟩; omega)

theorem before_zero (i : D.Occ) :
    D.normalBefore i = D.faceTag u 0 ↔ i = D.localOcc u 0 :=
  D.before_single u 0 (.inl rfl) i

theorem before_rim_zero (i : D.Occ) :
    D.normalBefore i = D.normalBefore (D.rimPos u 0) ↔
    i = D.rimPos u 0 ∨ ∃ hp : 0 < D.stemWidth u,
      i = D.rearPos u ⟨D.stemWidth u-1,by omega⟩ := by
  let k : D.LocalRank u := ⟨D.stemWidth u,by omega⟩
  have e : D.firstSlot u k = D.rimPos u 0 := D.firstSlot_rim u 0
  rw [← e,(D.firstSlot_read u k).2,D.before_rank_iff]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨h.1,(D.rearSlot_read u k h).2.1⟩
  rintro ⟨hp,rfl⟩
  exact ⟨⟨hp,le_rfl⟩,(D.rearSlot_read u k ⟨hp,le_rfl⟩).2.1.symm⟩

theorem before_rim_other (s : Fin 3) (hs : 0 < s.val) (i : D.Occ) :
    D.normalBefore i = D.normalBefore (D.rimPos u s) ↔ i = D.rimPos u s := by
  rw [← D.firstSlot_rim u s,(D.firstSlot_read u _).2]
  exact D.before_single u _ (.inr (Nat.lt_add_of_pos_right hs)) i

theorem before_width_zero (h : D.stemWidth u = 0) (k : D.LocalRank u) (i : D.Occ) :
    D.normalBefore i = D.rankTag u k ↔ i = D.firstSlot u k :=
  D.before_single u k (by omega) i

theorem before_zero_width_rim (h : D.stemWidth u = 0) (s : Fin 3) (i : D.Occ) :
    D.normalBefore i = D.normalBefore (D.rimPos u s) ↔ i = D.rimPos u s := by
  rw [← D.firstSlot_rim u s,(D.firstSlot_read u _).2]
  exact D.before_width_zero u h _ i

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
