import IU1077SpokeSeparation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- A point bearing a vertex name lies on a piece precisely at one
of that piece's two declared endpoints. -/
theorem page_vertex_iff (e : D.PagePiece) (v : D.PageVertex) :
    D.OnPiece e (D.pagePoint v) ↔ D.pageIncident e v := by
  refine ⟨?_,D.incident_on_piece⟩
  intro h
  rcases e with e|e|a <;> rcases v with i|s
  · exact ((D.arc_baseline_iff e i).mp h).imp (congrArg Sum.inl) (congrArg Sum.inl)
  · exact (D.center_off_arc e s h).elim
  · exact ((D.arc_baseline_iff e i).mp h).imp (congrArg Sum.inl) (congrArg Sum.inl)
  · exact (D.center_off_arc e s h).elim
  · exact .inr (D.pagePoint_injective (D.spoke_baseline (a := a) h rfl))
  exact .inl (D.pagePoint_injective (D.spoke_center (a := a) h rfl))

theorem named_baseline {e : D.PagePiece} {p : ℝ × ℝ}
    (h : D.OnPiece e p) (hz : p.2 = 0) : ∃ i, p = D.pagePoint (.inl i) := by
  rcases e with e|e|a
  · rcases D.arc_baseline (e := e) h hz with l|r
    · exact ⟨_,l⟩
    exact ⟨_,r⟩
  · rcases D.arc_baseline (e := e) h hz with l|r
    · exact ⟨_,l⟩
    exact ⟨_,r⟩
  exact ⟨_,D.spoke_baseline (a := a) h hz⟩

/-- All nine ordered color cases retain their own occurrence indices.
No path is replaced by a composite edge. -/
theorem meeting_named {e g : D.PagePiece} (ne : e ≠ g) {p : ℝ × ℝ}
    (h : D.OnPiece e p) (k : D.OnPiece g p) : ∃ v : D.PageVertex, p = D.pagePoint v := by
  rcases e with e|e|a <;> rcases g with g|g|b
  · exact (D.same_page_disjoint (e := e) (g := g) (fun he => ne (congrArg Sum.inl he)) h k).elim
  · obtain ⟨i,hi⟩ := D.named_baseline (e := .inl e) h (D.opposite_baseline (e := e) (g := g) h k)
    exact ⟨_,hi⟩
  · exact ⟨_,(D.raw_spoke_intersection (e := e) (a := b) h k).1⟩
  · obtain ⟨i,hi⟩ := D.named_baseline (e := .inl g) k (D.opposite_baseline (e := g) (g := e) k h)
    exact ⟨_,hi⟩
  · exact (D.same_page_disjoint (e := e) (g := g)
      (fun he => ne (congrArg Sum.inr (congrArg Sum.inl he))) h k).elim
  · exact (D.bank_spoke_disjoint (e := e) (a := b) h k).elim
  · exact ⟨_,(D.raw_spoke_intersection (e := g) (a := a) k h).1⟩
  · exact (D.bank_spoke_disjoint (e := g) (a := a) k h).elim
  exact ⟨_,(D.spoke_intersection (a := a) (b := b)
    (fun he => ne (congrArg Sum.inr (congrArg Sum.inr he))) h k).2⟩

theorem piece_intersection (e g : D.PagePiece) (ne : e ≠ g) (p : ℝ × ℝ) :
    D.OnPiece e p ∧ D.OnPiece g p ↔
    ∃ v : D.PageVertex, D.pageIncident e v ∧ D.pageIncident g v ∧ p = D.pagePoint v := by
  constructor
  · rintro ⟨he,hg⟩
    obtain ⟨v,rfl⟩ := D.meeting_named ne he hg
    exact ⟨v,(D.page_vertex_iff e v).mp he,(D.page_vertex_iff g v).mp hg,rfl⟩
  rintro ⟨v,he,hg,rfl⟩
  exact ⟨D.incident_on_piece he,D.incident_on_piece hg⟩

theorem piece_disjoint_iff (e g : D.PagePiece) (ne : e ≠ g) :
    Disjoint {p | D.OnPiece e p} {p | D.OnPiece g p} ↔
    ¬ ∃ v, D.pageIncident e v ∧ D.pageIncident g v := by
  rw [Set.disjoint_left]
  constructor
  · rintro h ⟨v,he,hg⟩
    exact h (D.incident_on_piece he) (D.incident_on_piece hg)
  intro h p he hg
  obtain ⟨v,ve,vg,_⟩ := (D.piece_intersection e g ne p).mp ⟨he,hg⟩
  exact h ⟨v,ve,vg⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
