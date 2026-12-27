import IU1077RawRoutes
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing
variable {G : Type} [Group G] {f : E →* G}
namespace Raw
variable {L p q : List (Port f)} {a b c : Port f} {i j k l : ℕ}

/-- For nonempty data these are exactly the original port indices. -/
def positions (h : 0 < L.length) : Fin L.length ≃ Position L where
  toFun i := pos L i.val
  invFun u := ⟨u.val,by have := u.isLt; omega⟩
  left_inv i := by
    apply Fin.ext
    exact ite_eq_left i.isLt
  right_inv u := pos_val u

def next (h : 0 < L.length) (u : Fin L.length) : Fin L.length :=
  ⟨if u.val+1 < L.length then u.val+1 else 0,by split <;> omega⟩

theorem next_pos (h : 0 < L.length) (u : Fin L.length) :
    positions h (next h u) = pos L (u.val+1) := pos_val (pos L (u.val+1))

theorem address (h : 0 < L.length) (u : Fin L.length) :
    Link L (seam L u).val (Quot.mk (Join L) (positions h u))
      (Quot.mk (Join L) (positions h (next h u))) := by
  rw [next_pos]
  exact ⟨u.val,L[u],List.getElem?_eq_getElem u.isLt,rfl,rfl,rfl⟩

/-- Every incidence comes from an original directed position. -/
theorem address_iff (h : 0 < L.length) (k : ℕ) (x y : Vertex L) :
    Link L k x y ↔ ∃ u : Fin L.length, k = (seam L u).val ∧
      x = Quot.mk (Join L) (positions h u) ∧ y = Quot.mk (Join L) (positions h (next h u)) := by
  constructor
  · rintro ⟨i,b,s,rfl,rfl,rfl⟩
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp s
    refine ⟨⟨i,hi⟩,rfl,rfl,?_⟩
    rw [next_pos]; rfl
  rintro ⟨u,rfl,rfl,rfl⟩
  exact address h u

theorem all_corners (h : 0 < L.length) (x : Vertex L) :
    ∃ u : Fin L.length, x = Quot.mk (Join L) (positions h u) := by
  induction x using Quot.inductionOn with
  | _ v => exact ⟨(positions h).symm v,congrArg (Quot.mk (Join L))
      ((positions h).apply_symm_apply v).symm⟩

theorem follow (L : List (Port f)) (i n : ℕ) (h : i+n = L.length) :
    Route L (corner L i) ((L.drop i).map Port.key) (corner L L.length) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.add_zero] at h
    rw [h,List.drop_eq_nil_of_le (le_refl _)]
    exact .nil _
  | succ n ih =>
    have hi : i < L.length := by omega
    rw [List.drop_eq_getElem_cons hi,List.map_cons]
    exact .step ⟨i,L[i],List.getElem?_eq_getElem hi,rfl,rfl,rfl⟩ (ih (i+1) (by omega))

/-- The actual cyclic order traverses the quotient with precisely the original keys. -/
theorem circuit (L : List (Port f)) :
    Route L (corner L 0) (L.map Port.key) (corner L 0) := by
  simpa only [List.drop_zero,wrap] using follow L 0 L.length (Nat.zero_add _)

end Raw
end IU1077.Cap.Development.Incidence.Sewing
