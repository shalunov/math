import IU1077ComponentReadback
import IU1077RouteReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- A position is taken only for an occurrence on this particular route. -/
def wirePos (s : D.Survivor) (i : D.Occ) (hi : i ∈ D.routeOcc s) :
    Fin (D.routeOcc s).length :=
  ⟨(D.routeOcc s).idxOf i,List.idxOf_lt_length_of_mem hi⟩

def wireAt (s : D.Survivor) (k : ℕ) (hk : k ≤ (D.routeWord s).length) : D.Occ :=
  (D.routeOcc s)[k]'(by rw [D.route_length]; omega)

theorem wireAt_mem (s : D.Survivor) (k : ℕ) (hk : k ≤ (D.routeWord s).length) :
    D.wireAt s k hk ∈ D.routeOcc s := List.getElem_mem _

theorem wirePos_bound (s : D.Survivor) {i : D.Occ} (h : i ∈ D.routeOcc s) :
    (D.wirePos s i h).val ≤ (D.routeWord s).length := by
  have e := (D.wirePos s i h).isLt
  have := D.route_length s
  omega

theorem wirePos_read (s : D.Survivor) {i : D.Occ} (h : i ∈ D.routeOcc s) :
    D.wireAt s (D.wirePos s i h).val (D.wirePos_bound s h) = i :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem h)

theorem wirePos_unique (s : D.Survivor) {i : D.Occ} (h : i ∈ D.routeOcc s)
    (k : ℕ) (hk : k ≤ (D.routeWord s).length) :
    D.wireAt s k hk = i ↔ k = (D.wirePos s i h).val := by
  have e := D.wirePos_read s h
  constructor
  · intro eq
    exact (D.route_spec s).2.2.1.getElem_inj_iff.mp (eq.trans e.symm)
  rintro rfl
  exact e

theorem wirePos_at (s : D.Survivor) (k : ℕ) (hk : k ≤ (D.routeWord s).length)
    (h : D.wireAt s k hk ∈ D.routeOcc s) :
    (D.wirePos s _ h).val = k := ((D.wirePos_unique s h k hk).mp rfl).symm

theorem wireAt_start (s : D.Survivor) : D.wireAt s 0 (Nat.zero_le _) = D.site s.val := rfl

theorem wireAt_end (s : D.Survivor) :
    D.wireAt s (D.routeWord s).length le_rfl = D.site (D.pair s.val) :=
  (D.route_spec s).1.last_occ

theorem wire_odd (s : D.Survivor) :
    (D.routeWord s).length = 2 * D.bankHops s.val + 1 :=
  (D.returnWord_read s.val).2.2.1

theorem wire_ends (s : D.Survivor) :
    (D.wirePos s _ (D.route_start s)).val = 0 ∧
    (D.wirePos s _ (D.route_finish s)).val = 2 * D.bankHops s.val + 1 := by
  refine ⟨((D.wirePos_unique s (D.route_start s) 0 _).mp (D.wireAt_start s)).symm,?_⟩
  exact (((D.wirePos_unique s (D.route_finish s) _ le_rfl).mp (D.wireAt_end s)).symm).trans
    (D.wire_odd s)

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
