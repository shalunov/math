import IU1077LocalMatching
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P) (u : D.Face)
noncomputable section

/-- Exactly the two crossed endpoint identifications along the two
renderings of one stem edge, within one cyclic face block. -/
inductive LocalJoin : D.LocalCorner u → D.LocalCorner u → Prop
  | tail (t : D.Along u) :
      LocalJoin (D.localFront u t) (D.localNext u (D.localRear u t))
  | tip (t : D.Along u) :
      LocalJoin (D.localNext u (D.localFront u t)) (D.localRear u t)

theorem local_chord (i j : D.LocalCorner u) :
    (D.localOcc u i < D.localOcc u j ∧
     D.bankMate (D.localOcc u i) = some (D.localOcc u j)) ↔
    ∃ t, i = D.localFront u t ∧ j = D.localRear u t := by
  constructor
  · rintro ⟨hlt,hm⟩
    obtain ⟨t,⟨rfl,h⟩|⟨rfl,h⟩⟩ := (D.local_bank_exact u i _).mp hm
    · exact ⟨t,rfl,D.local_injective u h⟩
    rw [h,D.local_rear_pos,D.local_front_pos] at hlt
    exact (lt_asymm hlt (D.front_before_rear u t)).elim
  rintro ⟨t,rfl,rfl⟩
  refine ⟨?_,(D.local_mates u t).1⟩
  rw [D.local_front_pos,D.local_rear_pos]
  exact D.front_before_rear u t

/-- Recover the defining generators using only the original partial
matching evaluated on the absolute positions of the block. -/
theorem local_join_iff (a b : D.LocalCorner u) :
    D.LocalJoin u a b ↔ ∃ i j : D.LocalCorner u,
      (D.localOcc u i < D.localOcc u j ∧
       D.bankMate (D.localOcc u i) = some (D.localOcc u j)) ∧
      ((a = i ∧ b = D.localNext u j) ∨ (a = D.localNext u i ∧ b = j)) := by
  constructor
  · intro h
    cases h with
    | tail t => exact ⟨_,_,(D.local_chord u _ _).mpr ⟨t,rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩
    | tip t => exact ⟨_,_,(D.local_chord u _ _).mpr ⟨t,rfl,rfl⟩,.inr ⟨rfl,rfl⟩⟩
  rintro ⟨i,j,hm,h⟩
  obtain ⟨t,rfl,rfl⟩ := (D.local_chord u i j).mp hm
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .tail t
  exact .tip t

abbrev LocalVertex := Quot (D.LocalJoin u)

def localClass (j : D.LocalCorner u) : D.LocalVertex u := Quot.mk (D.LocalJoin u) j

abbrev LocalRank := Fin (D.stemWidth u + 3)

/-- Local corner rank. Its well-definedness and completeness on the
quotient are proved separately from the definition of the generators. -/
def z (j : D.LocalCorner u) : D.LocalRank u :=
  ⟨if j.val ≤ D.stemWidth u + 2 then j.val else 2 * D.stemWidth u + 3 - j.val,
    by split <;> omega⟩

def localRep (i : D.LocalRank u) : D.LocalCorner u := ⟨i.val,by omega⟩

theorem local_z_rep (i : D.LocalRank u) : D.z u (D.localRep u i) = i := by
  apply Fin.ext
  exact ite_eq_left (show i.val ≤ D.stemWidth u+2 by omega)

theorem local_z_value (j : D.LocalCorner u) : (D.z u j).val =
    if j.val ≤ D.stemWidth u + 2 then j.val else 2 * D.stemWidth u + 3 - j.val := rfl

theorem local_next_val (j : D.LocalCorner u) : (D.localNext u j).val =
    if j.val+1 < 2 * D.stemWidth u+3 then j.val+1 else 0 := rfl

theorem local_z_front (t : D.Along u) :
    (D.z u (D.localFront u t)).val = t.val ∧
    (D.z u (D.localNext u (D.localFront u t))).val = t.val + 1 := by
  have ht : t.val < D.stemWidth u := t.isLt
  simp only [D.local_z_value,D.local_next_val,localFront]
  constructor <;> split_ifs <;> omega

theorem local_z_rear (t : D.Along u) :
    (D.z u (D.localRear u t)).val = t.val + 1 ∧
    (D.z u (D.localNext u (D.localRear u t))).val = t.val := by
  have ht : t.val < D.stemWidth u := t.isLt
  simp only [D.local_z_value,D.local_next_val,localRear]
  constructor <;> split_ifs <;> omega

theorem local_z_rim (i : Fin 3) :
    (D.z u (D.localRim u i)).val = D.stemWidth u + i.val ∧
    (D.z u (D.localNext u (D.localRim u i))).val = D.stemWidth u + (following i).val := by
  fin_cases i
  · change _ ∧ _ = D.stemWidth u + 1
    simp only [D.local_z_value,D.local_next_val,localRim]
    constructor <;> split_ifs <;> omega
  · change _ ∧ _ = D.stemWidth u + 2
    simp only [D.local_z_value,D.local_next_val,localRim]
    constructor <;> split_ifs <;> omega
  change _ ∧ _ = D.stemWidth u + 0
  simp only [D.local_z_value,D.local_next_val,localRim]
  constructor <;> split_ifs <;> omega

theorem local_join_sound (i j : D.LocalCorner u) (h : D.LocalJoin u i j) :
    D.z u i = D.z u j := by
  apply Fin.ext
  cases h with
  | tail t => exact (D.local_z_front u t).1.trans (D.local_z_rear u t).2.symm
  | tip t => exact (D.local_z_front u t).2.trans (D.local_z_rear u t).1.symm

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
