import IU1077LocalJoins
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P) (u : D.Face)
noncomputable section

def localRank : D.LocalVertex u → D.LocalRank u :=
  Quot.lift (D.z u) (D.local_join_sound u)

def localChoose (k : D.LocalRank u) : D.LocalVertex u :=
  D.localClass u (D.localRep u k)

theorem local_rank_class (j : D.LocalCorner u) :
    D.localRank u (D.localClass u j) = D.z u j := rfl

theorem local_rank_choose (k : D.LocalRank u) :
    D.localRank u (D.localChoose u k) = k := D.local_z_rep u k

theorem local_rep_fixed (j : D.LocalCorner u) (h : j.val ≤ D.stemWidth u + 2) :
    D.localRep u (D.z u j) = j := by
  apply Fin.ext
  exact ite_eq_left h

/-- At a rendered rear occurrence the representative is literally
the successor of the corresponding front occurrence. -/
theorem local_rep_rear (t : D.Along u) :
    D.localRep u (D.z u (D.localRear u t)) = D.localNext u (D.localFront u t) := by
  have ht : t.val < D.stemWidth u := t.isLt
  apply Fin.ext
  change (D.z u (D.localRear u t)).val = _
  rw [(D.local_z_rear u t).1,D.local_next_val]
  exact (ite_eq_left (show (D.localFront u t).val+1 < 2 * D.stemWidth u + 3
    from show t.val+1 < 2 * D.stemWidth u + 3 by omega)).symm

theorem local_normalize (j : D.LocalCorner u) :
    D.localClass u (D.localRep u (D.z u j)) = D.localClass u j := by
  by_cases h : j.val ≤ D.stemWidth u + 2
  · rw [D.local_rep_fixed u j h]
  obtain ⟨t,rfl,_⟩ := (D.local_is_rear u j).mp (lt_of_not_ge h)
  rw [D.local_rep_rear]
  exact Quot.sound (LocalJoin.tip t)

theorem local_choose_rank (q : D.LocalVertex u) :
    D.localChoose u (D.localRank u q) = q := by
  induction q using Quot.inductionOn with
  | _ j => exact D.local_normalize u j

/-- The codomain has the stem path followed by the two further triangle
corners. Its first triangle corner is also the last stem vertex. -/
def localEquiv : D.LocalVertex u ≃ Fin (D.stemWidth u + 3) where
  toFun := D.localRank u
  invFun := D.localChoose u
  left_inv := D.local_choose_rank u
  right_inv := D.local_rank_choose u

theorem local_equiv_class (j : D.LocalCorner u) :
    D.localEquiv u (D.localClass u j) = D.z u j := rfl

theorem local_class_iff (i j : D.LocalCorner u) :
    D.localClass u i = D.localClass u j ↔ D.z u i = D.z u j :=
  (D.localEquiv u).injective.eq_iff.symm

theorem local_relation_iff (i j : D.LocalCorner u) :
    Relation.EqvGen (D.LocalJoin u) i j ↔ D.z u i = D.z u j := by
  rw [← D.local_class_iff]
  exact ⟨Quot.eqvGen_sound,Quot.eqvGen_exact⟩

theorem local_rep_shape (k : D.LocalRank u) :
    (∃ t, D.localRep u k = D.localFront u t) ∨ (∃ i, D.localRep u k = D.localRim u i) := by
  rcases D.local_layout u (D.localRep u k) with h|h|⟨t,e⟩
  · exact .inl h
  · exact .inr h
  have bad := congrArg Fin.val e
  have ht : t.val < D.stemWidth u := t.isLt
  simp only [localRep,localRear] at bad
  omega

theorem local_unique (j : D.LocalCorner u) :
    ∃! k : D.LocalCorner u, k.val ≤ D.stemWidth u + 2 ∧
      Relation.EqvGen (D.LocalJoin u) j k := by
  refine ⟨D.localRep u (D.z u j),⟨?_,?_⟩,?_⟩
  · exact Nat.le_of_lt_succ (D.z u j).isLt
  · exact (D.local_relation_iff u j _).mpr (D.local_z_rep u _).symm
  rintro k ⟨h,hk⟩
  have e := (D.local_relation_iff u j k).mp hk
  rw [e,D.local_rep_fixed u k h]

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
