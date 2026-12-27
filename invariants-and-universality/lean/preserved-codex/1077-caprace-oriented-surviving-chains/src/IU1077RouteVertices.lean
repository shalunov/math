import IU1077RouteOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

variable (s : D.Survivor)

def routePiece (k : D.RouteIndex s) : D.PagePiece := (D.routePass s k).1

def hasCenter (q : D.SignedFace) :=
  q = D.faceLabel s.val ∨ q = D.faceLabel (D.pair s.val)

def routeVertex : D.PageVertex → Prop
  | .inl i => i ∈ D.routeOcc s
  | .inr q => D.hasCenter s q

theorem route_incident (k : D.RouteIndex s) (v : D.PageVertex) :
    D.pageIncident (D.routePiece s k) v ↔
      v = D.routeAt s k.val ∨ v = D.routeAt s (k.val+1) := by
  rw [routePiece,D.pass_incident,D.route_pass_ends]

theorem at_vertex (n : ℕ) (hn : n ≤ (D.routeOcc s).length+1) :
    D.routeVertex s (D.routeAt s n) := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    by_cases h : n < (D.routeOcc s).length
    · rw [D.route_joint s n h]
      exact List.getElem_mem h
    rw [show n = (D.routeOcc s).length by omega,D.route_last_vertex]
    exact Or.inr rfl

theorem incident_vertex {k : D.RouteIndex s} {v : D.PageVertex}
    (h : D.pageIncident (D.routePiece s k) v) : D.routeVertex s v := by
  rcases (D.route_incident s k v).mp h with e|e
  · rw [e]
    exact D.at_vertex s _ k.isLt.le
  rw [e]
  exact D.at_vertex s _ k.isLt

theorem vertex_coverage (v : D.PageVertex) :
    D.routeVertex s v ↔ ∃ k : D.RouteIndex s, D.pageIncident (D.routePiece s k) v := by
  constructor
  · rcases v with i|q
    · intro hi
      obtain ⟨j,hj⟩ := List.get_of_mem (show i ∈ D.routeOcc s from hi)
      let k : D.RouteIndex s := ⟨j.val,Nat.lt_succ_of_lt j.isLt⟩
      refine ⟨k,(D.route_incident s k _).mpr (.inr ?_)⟩
      rw [D.route_joint s k.val (show j.val < _ from j.isLt)]
      exact congrArg Sum.inl hj.symm
    intro h
    rcases (show D.hasCenter s q from h) with e|e
    · exact ⟨0,(D.route_incident s 0 _).mpr (.inl (congrArg Sum.inr e))⟩
    refine ⟨Fin.last _,(D.route_incident s _ _).mpr (.inr ?_)⟩
    rw [Fin.val_last,D.route_last_vertex,e]
  rintro ⟨k,h⟩
  exact D.incident_vertex s h

/-- Each piece touches at least one actual occurrence, including both spokes. -/
theorem piece_occurrence (k : D.RouteIndex s) :
    ∃ i : D.Occ, D.pageIncident (D.routePiece s k) (.inl i) := by
  have hk := k.isLt
  have h := (D.route_bounds s).1
  by_cases e : k.val = 0
  · refine ⟨D.site s.val,(D.route_incident s _ _).mpr (.inr ?_)⟩
    rw [e,D.route_first_site]
  have h₀ : k.val-1 < (D.routeOcc s).length := by omega
  refine ⟨(D.routeOcc s)[k.val-1],(D.route_incident s _ _).mpr (.inl ?_)⟩
  exact (D.route_joint s (k.val-1) h₀).symm.trans
    (congrArg (D.routeAt s) (Nat.sub_add_cancel (by omega)))

def routeImage : Set (ℝ × ℝ) :=
  ⋃ k : D.RouteIndex s, {p | D.OnPiece (D.routePiece s k) p}

theorem image_mem (p : ℝ × ℝ) :
    p ∈ D.routeImage s ↔ ∃ k : D.RouteIndex s, D.OnPiece (D.routePiece s k) p :=
  Set.mem_iUnion

theorem image_vertex (v : D.PageVertex) :
    D.pagePoint v ∈ D.routeImage s ↔ D.routeVertex s v := by
  rw [D.image_mem,D.vertex_coverage]
  exact exists_congr (fun k => D.page_vertex_iff _ _)

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
