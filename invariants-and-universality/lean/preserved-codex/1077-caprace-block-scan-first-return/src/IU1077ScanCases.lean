import IU1077ScanReturn
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem scan_triangle (u : D.Face) :
    (D.FirstBlockReturn (D.onRim u 0) 1 ∧
      D.blockNext (D.site (D.onRim u 0)) = D.site (D.onRim u 1)) ∧
    (D.FirstBlockReturn (D.onRim u 1) 1 ∧
      D.blockNext (D.site (D.onRim u 1)) = D.site (D.onRim u 2)) ∧
    (D.FirstBlockReturn (D.onRim u 2) (2 * D.stemWidth u + 1) ∧
      D.scanAt (D.onRim u 2) (2 * D.stemWidth u + 1) = D.site (D.onRim u 0)) :=
  ⟨⟨(D.scan_first_iff _ _).mpr rfl,D.scan_rim_zero u⟩,
   ⟨(D.scan_first_iff _ _).mpr rfl,D.scan_rim_one u⟩,
   ⟨(D.scan_first_iff _ _).mpr rfl,D.wrap_finish u⟩⟩

theorem scan_rim_read (u : D.Face) (j : Fin 3) :
    let a := D.onRim u j
    let i := D.scanAt a (D.scanTime a)
    i = D.rimPos u (following j) ∧
    i.val = D.offset u.val + (D.stemWidth u + (following j).val) ∧
    D.port i = (D.tile u).edge (following j) ∧ D.reading i = D.atSide (D.sigma a) := by
  dsimp only
  rw [D.scan_finish]
  exact ⟨rfl,D.rim_val _ _,D.rim_read _ _,D.site_read _⟩

theorem scan_border_read (k : Fin D.perimeter.length) :
    let i := D.site (.inr k)
    D.FreeOcc i ∧ i = D.borderPos k ∧
    i.val = D.offset D.faces.length + (D.perimeter.length - 1 - k.val) ∧
    D.port i = mate (D.boundary.get (D.borderIndex k)) ∧
    D.reading i = D.reverseArrow (D.perimeter.get k) ∧
    D.FirstBlockReturn (.inr k) 1 ∧ D.blockNext i = D.site (.inr (cyclicPrev k)) ∧
    D.FreeOcc (D.blockNext i) ∧
    D.reading (D.blockNext i) = D.reverseArrow (D.perimeter.get (cyclicPrev k)) := by
  dsimp only
  rw [(D.blockNext_border k).1]
  refine ⟨D.site_free _,rfl,?_,D.border_read _,D.site_read _,
    (D.scan_first_iff _ _).mpr rfl,rfl,D.site_free _,D.site_read _⟩
  rw [site,D.border_val,← D.full_offset,← D.border_size]

theorem scan_border_wrap (h : 0 < D.perimeter.length) :
    let first : Fin D.perimeter.length := ⟨0,h⟩
    let last : Fin D.perimeter.length := ⟨D.perimeter.length-1,by omega⟩
    D.FirstBlockReturn (.inr first) 1 ∧
    D.scanAt (.inr first) 1 = D.site (.inr last) ∧
    (D.scanAt (.inr first) 1).val = D.offset D.faces.length := by
  intro first last
  have e : D.scanAt (.inr first) 1 = D.site (.inr last) := (D.blockNext_border_wrap h).1
  refine ⟨(D.scan_first_iff _ _).mpr rfl,e,?_⟩
  rw [e,(D.scan_border_read last).2.2.1]
  simp [last]

theorem scan_border_singleton (h : D.perimeter.length = 1) (k : Fin D.perimeter.length) :
    D.FirstBlockReturn (.inr k) 1 ∧ D.blockNext (D.site (.inr k)) = D.site (.inr k) ∧
    D.sigma (.inr k) = .inr k :=
  ⟨(D.scan_first_iff _ _).mpr rfl,(D.blockNext_border_singleton h k).1,D.exterior_singleton h k⟩

theorem scan_border_empty (h : D.perimeter.length = 0) :
    IsEmpty (Fin D.perimeter.length) ∧
    ∀ a : D.Address, ∃ u j, a = D.onRim u j ∧
      D.scanAt a (D.scanTime a) = D.site (D.onRim u (following j)) := by
  refine ⟨(D.empty_exterior h).1,fun a => ?_⟩
  obtain ⟨u,j,rfl⟩ := (D.empty_exterior h).2 a
  exact ⟨u,j,rfl,D.scan_finish _⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
