import IU1077RouteIntersections
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- The original letter, the sorted arc name, and the traversal bit
are tied to the very same position of the original certificate. -/
theorem route_step_read (s : D.Survivor) (k : ℕ) (h : k < (D.routeWord s).length) :
    let i := (D.routeOcc s)[k]'(by rw [D.route_length]; omega)
    let letter := (D.routeWord s)[k]
    let b := D.routePass s ⟨k+1,by rw [D.route_length]; omega⟩
    D.Stroke letter.1 i letter.2 ∧
    D.passEnds b = (.inl i,.inl letter.2) ∧
    ∃ e : D.PageArc letter.1, b.1 = D.arcName letter.1 e ∧
      ((e.val = (i,letter.2) ∧ b.2 = true ∧ i < letter.2) ∨
       (e.val = (letter.2,i) ∧ b.2 = false ∧ letter.2 < i)) := by
  dsimp only
  rw [D.pass_letter s k h]
  have e := (D.route_spec s).1.letter k h
  exact ⟨e,D.stroke_ends e,D.sortedArc e,rfl,D.sorted_arc_read e⟩

theorem route_sequence (s : D.Survivor) :
    Finite (D.RouteIndex s) ∧
    D.site s.val < D.site (D.pair s.val) ∧
    D.Follows (D.site s.val) (D.routeWord s) (D.site (D.pair s.val)) ∧
    (∃ n, (D.routeWord s).map Prod.fst = colours n ∧ (D.routeWord s).length = 2*n+1) ∧
    (D.routeOcc s).Nodup ∧
    D.routePass s 0 = (.inr (.inr s.val),true) ∧
    (∀ k : ℕ, ∀ h : k < (D.routeWord s).length,
      D.routePass s ⟨k+1,by rw [D.route_length]; omega⟩ =
      D.strokePass ((D.route_spec s).1.letter k h)) ∧
    D.routePass s (Fin.last (D.routeOcc s).length) = (.inr (.inr (D.pair s.val)),false) ∧
    (∀ k : D.RouteIndex s,
      D.passEnds (D.routePass s k) = (D.routeAt s k.val,D.routeAt s (k.val+1))) ∧
    Function.Injective (D.routePiece s) ∧
    (∀ v : D.PageVertex, D.routeVertex s v ↔
      ∃ k : D.RouteIndex s, D.pageIncident (D.routePiece s k) v) ∧
    (∀ v : D.PageVertex, D.pagePoint v ∈ D.routeImage s ↔ D.routeVertex s v) :=
  ⟨inferInstance,s.property,(D.route_spec s).1,(D.route_spec s).2.1,
   (D.route_spec s).2.2.1,D.pass_first s,D.pass_letter s,D.pass_last s,
   D.route_pass_ends s,D.route_piece_injective s,D.vertex_coverage s,D.image_vertex s⟩

/-- Endpoint, intersection, and complement statements for the actual
oriented surviving chains, before any topological identifications. -/
theorem surviving_chains :
    Finite D.Survivor ∧
    (∀ a : D.Address, D.site a ≠ D.site (D.pair a) ∧
      ∃! s : D.Survivor, a = s.val ∨ a = D.pair s.val) ∧
    (∀ (s t : D.Survivor) (i : D.Occ), i ∈ D.routeOcc s → i ∈ D.routeOcc t → s = t) ∧
    (∀ (s : D.Survivor) (i j : D.RouteIndex s), i < j → ∀ p : ℝ × ℝ,
      D.OnPiece (D.routePiece s i) p ∧ D.OnPiece (D.routePiece s j) p ↔
      (i.val+1 = j.val ∧ p = D.pagePoint (D.routeAt s j.val)) ∨
      (i.val = 0 ∧ j.val = (D.routeOcc s).length ∧
        D.faceLabel s.val = D.faceLabel (D.pair s.val) ∧ p = D.pagePoint (.inr (D.faceLabel s.val)))) ∧
    (∀ s t : D.Survivor, s ≠ t → ∀ p : ℝ × ℝ,
      p ∈ D.routeImage s ∧ p ∈ D.routeImage t ↔
      ∃ q : D.SignedFace, D.hasCenter s q ∧ D.hasCenter t q ∧ p = D.pagePoint (.inr q)) ∧
    (∀ i : D.Occ, i ∈ D.unusedOcc ↔ ∀ s : D.Survivor, i ∉ D.routeOcc s) ∧
    (∀ i ∈ D.unusedOcc, D.StemOcc i ∧ ∀ c : Hue, ∃! j, D.Stroke c i j ∧ j ∈ D.unusedOcc) := by
  refine ⟨D.finite_survivors,fun a => ⟨D.paired_sites_ne a,D.pair_orientation a⟩,
    fun _ _ _ h k => D.common_occurrence h k,?_,D.between_routes,D.unused_iff,
    fun i h => ⟨D.unused_stem h,D.unused_neighbor h⟩⟩
  intro s i j lt p
  rw [D.within_route s i j lt p]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨e,h⟩
    exact ⟨e,h.trans (congrArg D.pagePoint (D.consecutive_joint s e).1.symm)⟩
  rintro ⟨e,h⟩
  exact ⟨e,h.trans (congrArg D.pagePoint (D.consecutive_joint s e).1)⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
