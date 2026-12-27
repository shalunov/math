import IU1077RawOnlyOrbit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- A tag can reach a block start using only raw seams. The reachability
test is on disjoint local tags, before the start identifications. -/
def WeldReach (v : D.NormalCorner) : Prop :=
  ∃ z : D.NormalCorner, D.IsBlockStart z ∧ Relation.EqvGen D.RawOnly v z

theorem weldReach_start {v : D.NormalCorner} (h : D.IsBlockStart v) : D.WeldReach v :=
  ⟨v,h,.refl _⟩

theorem weldReach_transport {v w : D.NormalCorner} (h : Relation.EqvGen D.RawOnly v w)
    (k : D.WeldReach w) : D.WeldReach v := by
  obtain ⟨z,hz,e⟩ := k
  exact ⟨z,hz,.trans _ _ _ h e⟩

theorem weldReach_iff (v : D.NormalCorner) :
    D.WeldReach v ↔
      Relation.EqvGen D.RawOnly v D.rootTag ∨
      (∃ u : D.Face, Relation.EqvGen D.RawOnly v (D.faceTag u 0)) ∨
      (∃ h : 0 < D.perimeter.length, Relation.EqvGen D.RawOnly v (D.exteriorTag ⟨0,h⟩)) := by
  constructor
  · rintro ⟨z,h,e⟩
    cases h with
    | root => exact .inl e
    | face u => exact .inr (.inl ⟨u,e⟩)
    | exterior hp => exact .inr (.inr ⟨hp,e⟩)
  rintro (e|⟨u,e⟩|⟨hp,e⟩)
  · exact ⟨_,.root,e⟩
  · exact ⟨_,.face u,e⟩
  exact ⟨_,.exterior hp,e⟩

theorem weldReach_no_exterior (hp : D.perimeter.length = 0) (v : D.NormalCorner) :
    D.WeldReach v ↔ Relation.EqvGen D.RawOnly v D.rootTag ∨
      ∃ u : D.Face, Relation.EqvGen D.RawOnly v (D.faceTag u 0) := by
  rw [D.weldReach_iff]
  refine or_congr Iff.rfl ?_
  exact ⟨fun h => h.resolve_right (fun ⟨p,_⟩ => p.ne' hp),Or.inl⟩

theorem rawOnly_normal {v w : D.NormalCorner} (h : Relation.EqvGen D.RawOnly v w) :
    Relation.EqvGen D.NormalJoin v w := by
  induction h with
  | rel _ _ e =>
    cases e with
    | seam i j p => exact .rel _ _ (.seam i j p)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik

theorem weldReach_root {v : D.NormalCorner} (h : D.WeldReach v) :
    Relation.EqvGen D.NormalJoin v D.rootTag := by
  obtain ⟨z,hz,e⟩ := h
  refine .trans _ z _ (D.rawOnly_normal e) ?_
  cases hz with
  | root => exact .refl _
  | face u => exact .symm _ _ (.rel _ _ (.face u))
  | exterior hp => exact .symm _ _ (.rel _ _ (.exterior hp))

/-- The only new equalities introduced by the root weld are between
raw classes that each contain a literal block start. -/
theorem raw_weld_split (v w : D.NormalCorner) :
    Relation.EqvGen D.NormalJoin v w ↔
    Relation.EqvGen D.RawOnly v w ∨ (D.WeldReach v ∧ D.WeldReach w) := by
  constructor
  · intro e
    induction e with
    | rel _ _ h =>
      cases h with
      | seam i j p => exact .inl (.rel _ _ (.seam i j p))
      | face u => exact .inr ⟨D.weldReach_start .root,D.weldReach_start (.face u)⟩
      | exterior hp => exact .inr ⟨D.weldReach_start .root,D.weldReach_start (.exterior hp)⟩
    | refl => exact .inl (.refl _)
    | symm _ _ _ ih =>
      exact ih.imp (fun p => .symm _ _ p) And.symm
    | trans _ _ _ _ _ ih ik =>
      rcases ih with p|⟨a,b⟩ <;> rcases ik with q|⟨c,d⟩
      · exact .inl (.trans _ _ _ p q)
      · exact .inr ⟨D.weldReach_transport p c,d⟩
      · exact .inr ⟨a,D.weldReach_transport (.symm _ _ q) b⟩
      exact .inr ⟨a,d⟩
  rintro (e|⟨h,k⟩)
  · exact D.rawOnly_normal e
  exact .trans _ _ _ (D.weldReach_root h) (.symm _ _ (D.weldReach_root k))

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
