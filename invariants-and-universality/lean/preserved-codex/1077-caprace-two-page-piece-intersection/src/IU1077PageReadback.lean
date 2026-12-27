import IU1077PieceIntersection
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem fan_site_incidence (a : D.Address) :
    (∃! e : D.PageArc .raw, D.pageIncident (.inl e) (.inl (D.site a))) ∧
    (∀ e : D.PageArc .bank, ¬ D.pageIncident (.inr (.inl e)) (.inl (D.site a))) ∧
    (∀ b : D.Address, D.pageIncident (.inr (.inr b)) (.inl (D.site a)) ↔ a = b) := by
  simp only [pageIncident,pageEnds,Sum.inl.injEq,reduceCtorEq,false_or]
  refine ⟨D.raw_incident _,fun e => ?_,fun b => D.site_injective.eq_iff⟩
  exact not_or_intro (D.bank_avoids_site a e).1 (D.bank_avoids_site a e).2

theorem rim_serial (u : D.Face) (i : Fin 3) :
    (D.site (D.onRim u i)).val = D.offset u.val + (D.stemWidth u + i.val) ∧
    D.sigma (D.onRim u i) = D.onRim u (cyclicNext i) :=
  ⟨D.rim_val u i,D.onRim_step u i⟩

theorem fan_empty_exterior (h : D.perimeter.length = 0) :
    (∀ s : D.SignedFace, ∃ u : D.Face, s = .inl u) ∧
    (∀ a : D.Address, ∃ u j, a = .inl (u,j)) := by
  refine ⟨?_,(D.empty_exterior h).2⟩
  rintro (u|k)
  · exact ⟨u,rfl⟩
  exact (Nat.ne_of_gt k.down h).elim

theorem fan_singleton_exterior (h : D.perimeter.length = 1) :
    ∃! k : Fin D.perimeter.length,
      D.sigma (.inr k) = .inr k ∧
      (D.site (.inr k)).val = D.offset D.faces.length ∧
      D.centerX (D.faceLabel (.inr k)) = D.posX (D.site (.inr k)) ∧
      (∀ a : D.Address, D.faceLabel a = D.faceLabel (.inr k) → a = .inr k) := by
  let k : Fin D.perimeter.length := ⟨0,by omega⟩
  have only (j : Fin D.perimeter.length) : j = k := by
    have hj := j.isLt
    apply Fin.ext
    change j.val = 0
    omega
  refine ⟨k,⟨D.exterior_singleton h k,?_,rfl,?_⟩,fun j _ => only j⟩
  · rw [D.exterior_rank,only k.rev]
    rfl
  rintro (⟨u,j⟩|i) he
  · cases he
  exact congrArg Sum.inr (only i)

theorem upper_graph (e : D.PageArc .raw) (X Y : ℝ) :
    D.OnPiece (.inl e) (X,Y) ↔ D.posX e.val.1 ≤ X ∧ X ≤ D.posX e.val.2 ∧
      Y = (X - D.posX e.val.1) * (D.posX e.val.2 - X) := Iff.rfl

theorem lower_graph (e : D.PageArc .bank) (X Y : ℝ) :
    D.OnPiece (.inr (.inl e)) (X,Y) ↔ D.posX e.val.1 ≤ X ∧ X ≤ D.posX e.val.2 ∧
      Y = -((X - D.posX e.val.1) * (D.posX e.val.2 - X)) := Iff.rfl

theorem fan_graph (a : D.Address) (p : ℝ × ℝ) :
    D.OnPiece (.inr (.inr a)) p ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      p = ((1-t) * D.centerX (D.faceLabel a) + t * D.posX (D.site a), (t-1)/2) := Iff.rfl

/-- The occurrence and signed-face drawing, one named piece at a time.
This does not concatenate pieces or identify any of their vertices. -/
theorem page_piece_readback :
    Finite D.PageVertex ∧ Finite D.PagePiece ∧
    Function.Injective D.pagePoint ∧
    (∀ v : D.PageVertex, ∃ e, D.pageIncident e v) ∧
    (∀ e : D.PagePiece,
      (D.pageEnds e).1 ≠ (D.pageEnds e).2 ∧
      D.OnPiece e (D.pagePoint (D.pageEnds e).1) ∧
      D.OnPiece e (D.pagePoint (D.pageEnds e).2)) ∧
    (∀ e v, D.OnPiece e (D.pagePoint v) ↔ D.pageIncident e v) ∧
    (∀ e g : D.PagePiece, e ≠ g → ∀ p : ℝ × ℝ,
      D.OnPiece e p ∧ D.OnPiece g p ↔
      ∃ v : D.PageVertex, D.pageIncident e v ∧ D.pageIncident g v ∧ p = D.pagePoint v) ∧
    (∀ e g : D.PagePiece, e ≠ g →
      (Disjoint {p | D.OnPiece e p} {p | D.OnPiece g p} ↔
        ¬ ∃ v, D.pageIncident e v ∧ D.pageIncident g v)) :=
  ⟨D.page_finite.1,D.page_finite.2,D.pagePoint_injective,D.page_has_incidence,
   fun e => ⟨D.pageEnds_ne e,D.page_endpoints e⟩,D.page_vertex_iff,
   D.piece_intersection,D.piece_disjoint_iff⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
