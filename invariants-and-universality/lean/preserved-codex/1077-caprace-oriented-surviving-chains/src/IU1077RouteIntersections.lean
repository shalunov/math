import IU1077RouteJoints
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- The original real-plane theorem applied to the serialized
pieces of one history. The first alternative indexes an actual
occurrence. The second retains a possible common closing center. -/
theorem within_route (s : D.Survivor) (i j : D.RouteIndex s) (lt : i < j) (p : ℝ × ℝ) :
    D.OnPiece (D.routePiece s i) p ∧ D.OnPiece (D.routePiece s j) p ↔
    (i.val+1 = j.val ∧ p = D.pagePoint (.inl
      ((D.routeOcc s)[i.val]'(by have := j.isLt; have : i.val < j.val := lt; omega)))) ∨
    (i.val = 0 ∧ j.val = (D.routeOcc s).length ∧
      D.faceLabel s.val = D.faceLabel (D.pair s.val) ∧ p = D.pagePoint (.inr (D.faceLabel s.val))) := by
  rw [D.page_piece_readback.2.2.2.2.2.2.1 _ _ (D.ordered_piece_ne s i j lt)]
  constructor
  · rintro ⟨v,h,k,rfl⟩
    rcases (D.shared_endpoints s i j lt v).mp ⟨h,k⟩ with ⟨e,hv⟩|⟨a,b,c,hv⟩
    · exact .inl ⟨e,congrArg D.pagePoint (hv.trans (D.consecutive_joint s e).1)⟩
    exact .inr ⟨a,b,c,congrArg D.pagePoint hv⟩
  rintro (⟨e,hp⟩|⟨a,b,c,hp⟩)
  · obtain ⟨h,k⟩ := (D.shared_endpoints s i j lt (D.routeAt s j.val)).mpr (.inl ⟨e,rfl⟩)
    exact ⟨_,h,k,hp.trans (congrArg D.pagePoint (D.consecutive_joint s e).1.symm)⟩
  obtain ⟨h,k⟩ := (D.shared_endpoints s i j lt (.inr (D.faceLabel s.val))).mpr
    (.inr ⟨a,b,c,rfl⟩)
  exact ⟨_,h,k,hp⟩

theorem first_last_meet (s : D.Survivor) (p : ℝ × ℝ) :
    D.OnPiece (D.routePiece s 0) p ∧
      D.OnPiece (D.routePiece s (Fin.last (D.routeOcc s).length)) p ↔
    D.faceLabel s.val = D.faceLabel (D.pair s.val) ∧
      p = D.pagePoint (.inr (D.faceLabel s.val)) := by
  have hn := (D.route_bounds s).1
  have lt : (0 : D.RouteIndex s) < Fin.last (D.routeOcc s).length :=
    show 0 < (D.routeOcc s).length by omega
  rw [D.within_route s _ _ lt]
  constructor
  · rintro (⟨h,_⟩|⟨_,_,h⟩)
    · change 0+1 = (D.routeOcc s).length at h
      omega
    exact h
  exact fun h => .inr ⟨rfl,rfl,h⟩

theorem different_pieces {s t : D.Survivor} (ne : s ≠ t)
    (i : D.RouteIndex s) (j : D.RouteIndex t) : D.routePiece s i ≠ D.routePiece t j := by
  intro e
  obtain ⟨k,hk⟩ := D.piece_occurrence s i
  have hs : k ∈ D.routeOcc s := D.incident_vertex s hk
  rw [e] at hk
  have ht : k ∈ D.routeOcc t := D.incident_vertex t hk
  exact ne (D.common_occurrence hs ht)

theorem shared_route_vertex {s t : D.Survivor} (ne : s ≠ t) (v : D.PageVertex) :
    D.routeVertex s v ∧ D.routeVertex t v ↔
      ∃ q : D.SignedFace, D.hasCenter s q ∧ D.hasCenter t q ∧ v = .inr q := by
  constructor
  · rcases v with k|q
    · rintro ⟨hs,ht⟩
      exact (ne (D.common_occurrence (z := k) hs ht)).elim
    exact fun h => ⟨q,h.1,h.2,rfl⟩
  rintro ⟨q,hs,ht,rfl⟩
  exact ⟨hs,ht⟩

/-- Intersecting the actual finite unions retains precisely the
common signed-face centers. Repeated face labels are allowed. -/
theorem between_routes (s t : D.Survivor) (ne : s ≠ t) (p : ℝ × ℝ) :
    p ∈ D.routeImage s ∧ p ∈ D.routeImage t ↔
    ∃ q : D.SignedFace, D.hasCenter s q ∧ D.hasCenter t q ∧ p = D.pagePoint (.inr q) := by
  constructor
  · rintro ⟨hs,ht⟩
    obtain ⟨i,hi⟩ := (D.image_mem s p).mp hs
    obtain ⟨j,hj⟩ := (D.image_mem t p).mp ht
    obtain ⟨v,h,k,rfl⟩ := (D.piece_intersection _ _ (D.different_pieces ne i j) p).mp ⟨hi,hj⟩
    obtain ⟨q,hq,kq,rfl⟩ := (D.shared_route_vertex ne v).mp
      ⟨D.incident_vertex s h,D.incident_vertex t k⟩
    exact ⟨q,hq,kq,rfl⟩
  rintro ⟨q,hs,ht,rfl⟩
  exact ⟨(D.image_vertex s _).mpr hs,(D.image_vertex t _).mpr ht⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
