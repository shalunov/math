import IU1077WirePartition
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem wire_same_address (a : D.Address) (b c : Bool) :
    Relation.EqvGen D.Crossed (D.site a,b) (D.site a,c) ↔ b = c := by
  obtain ⟨s,h,_⟩ := D.site_visited a
  exact D.wire_same_site s h b c

/-- Use the orientation already chosen by the original paired sites. -/
theorem wire_pair_iff (a : D.Address) (b c : Bool) :
    Relation.EqvGen D.Crossed (D.site a,b) (D.site (D.pair a),c) ↔ c = !b := by
  obtain ⟨s,h,_⟩ := D.pair_orientation a
  rcases h with rfl|rfl
  · exact D.wire_endpoint_iff s b c
  rw [D.matching.1 s.val]
  constructor
  · intro e
    have flip := (D.wire_endpoint_iff s c b).mp (.symm _ _ e)
    rw [flip,Bool.not_not]
  intro flip
  exact .symm _ _ ((D.wire_endpoint_iff s c b).mpr (by rw [flip,Bool.not_not]))

/-- The two-site theorem from the original Raw/Bank components
excludes any other surviving address. -/
theorem wire_address_iff (a d : D.Address) (b c : Bool) :
    Relation.EqvGen D.Crossed (D.site a,b) (D.site d,c) ↔
      (d = a ∧ c = b) ∨ (d = D.pair a ∧ c = !b) := by
  constructor
  · intro h
    rcases (D.component_sites a d).mp (D.crossed_project h) with rfl|rfl
    · exact .inl ⟨rfl,((D.wire_same_address d b c).mp h).symm⟩
    exact .inr ⟨rfl,(D.wire_pair_iff a b c).mp h⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,h⟩)
  · exact .refl _
  exact (D.wire_pair_iff a b c).mpr h

theorem wire_before_after (a : D.Address) :
    Relation.EqvGen D.Crossed (D.site a,false) (D.site (D.pair a),true) ∧
    Relation.EqvGen D.Crossed (D.site a,true) (D.site (D.pair a),false) ∧
    ¬ Relation.EqvGen D.Crossed (D.site a,false) (D.site a,true) := by
  exact ⟨(D.wire_pair_iff a _ _).mpr rfl,(D.wire_pair_iff a _ _).mpr rfl,
    fun h => Bool.false_ne_true ((D.wire_same_address a _ _).mp h)⟩

theorem wire_direct_iff (s : D.Survivor) :
    (D.routeWord s).length = 1 ↔ D.Stroke .raw (D.site s.val) (D.site (D.pair s.val)) := by
  rw [D.wire_odd,← D.rawMate_eq,← D.immediate_iff]
  omega

theorem wire_direct (s : D.Survivor) (h : (D.routeWord s).length = 1) :
    D.routeWord s = [(.raw,D.site (D.pair s.val))] ∧
    D.routeOcc s = [D.site s.val,D.site (D.pair s.val)] ∧
    (∀ i ∈ D.routeOcc s, D.FreeOcc i) ∧
    (∀ i ∈ D.routeOcc s, ∀ j : D.Occ, ¬ D.Stroke .bank i j) ∧
    (∀ b : Bool, D.Crossed (D.site s.val,b) (D.site (D.pair s.val),!b) ∧
      D.Crossed (D.site (D.pair s.val),!b) (D.site s.val,b)) := by
  have e := (D.wire_direct_iff s).mp h
  have ew : D.routeWord s = [(.raw,D.site (D.pair s.val))] := by
    symm
    apply D.route_word_unique s (n := 0)
    · rw [Follows,Follows]
      exact ⟨e,rfl⟩
    rfl
  have occ : D.routeOcc s = [D.site s.val,D.site (D.pair s.val)] := by
    rw [routeOcc,ew]
    rfl
  have free : ∀ i ∈ D.routeOcc s, D.FreeOcc i := by
    rw [occ]
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact D.site_free _
    rw [List.mem_singleton.mp hi]
    exact D.site_free _
  exact ⟨ew,occ,free,free,D.crossed_stroke e⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
