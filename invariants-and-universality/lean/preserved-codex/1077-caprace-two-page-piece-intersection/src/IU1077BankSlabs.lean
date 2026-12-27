import IU1077FanSlabs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem bank_padding (u : D.Face) (t : D.Along u) :
    (D.frontPos u t).val + 1 ≤ (D.slabLeft (.inl u)).val ∧
    (D.slabRight (.inl u)).val + 1 ≤ (D.rearPos u t).val := by
  have ht : t.val < D.stemWidth u := t.isLt
  rw [D.front_val,(D.rim_coordinates u).1,(D.rim_coordinates u).2.2,D.rear_val]
  omega

theorem bank_after_rim {u v : D.Face} (h : v < u) (t : D.Along u) :
    D.slabRight (.inl v) < D.frontPos u t := by
  have e := D.local_before v h (D.localRim v 2) (D.localFront u t)
  rw [D.local_rim_pos,D.local_front_pos] at e
  exact e

theorem bank_before_rim {u v : D.Face} (h : u < v) (t : D.Along u) :
    D.rearPos u t < D.slabLeft (.inl v) := by
  have e := D.local_before u h (D.localRear u t) (D.localRim v 0)
  rw [D.local_rear_pos,D.local_rim_pos] at e
  exact e

theorem bank_before_outside (u : D.Face) (t : D.Along u)
    (p : PLift (0 < D.perimeter.length)) : D.rearPos u t < D.slabLeft (.inr p) := by
  have e := D.local_before_border u (D.localRear u t) (Fin.rev ⟨0,p.down⟩)
  rw [D.local_rear_pos] at e
  exact e

theorem bank_slab_face (u : D.Face) (t : D.Along u) {s : D.SignedFace} {X : ℝ}
    (hs : D.InSlab s X) (hl : D.posX (D.frontPos u t) ≤ X) (hr : X ≤ D.posX (D.rearPos u t)) :
    s = .inl u := by
  rcases s with v|p
  · rcases lt_trichotomy u v with h|h|h
    · exact ((D.posX_lt (D.bank_before_rim h t)).not_ge (hs.1.trans hr)).elim
    · exact congrArg Sum.inl h.symm
    exact ((D.posX_lt (D.bank_after_rim h t)).not_ge (hl.trans hs.2)).elim
  exact ((D.posX_lt (D.bank_before_outside u t p)).not_ge (hs.1.trans hr)).elim

theorem posX_gap {i j : D.Occ} (h : i.val + 1 ≤ j.val) : D.posX i + 1 ≤ D.posX j := by
  have e : ((i.val + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr h
  simpa only [Nat.cast_add,Nat.cast_one,posX] using e

/-- The whole common horizontal range has at least unit clearance
from both endpoints of the lower arc. -/
theorem bank_slab_gap (e : D.PageArc .bank) {s : D.SignedFace} {X : ℝ}
    (hs : D.InSlab s X) (hl : D.posX e.val.1 ≤ X) (hr : X ≤ D.posX e.val.2) :
    1 ≤ X - D.posX e.val.1 ∧ 1 ≤ D.posX e.val.2 - X := by
  obtain ⟨u,t,left,right⟩ := D.bank_stem_index e
  rw [left] at hl ⊢
  rw [right] at hr ⊢
  have eq := D.bank_slab_face u t hs hl hr
  subst s
  obtain ⟨a,b⟩ := D.bank_padding u t
  have p := (D.posX_gap a).trans hs.1
  have q := (add_le_add_left hs.2 1).trans (D.posX_gap b)
  constructor <;> linarith only [p,q]

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
