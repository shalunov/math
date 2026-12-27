import IU1077CurveCollisions
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

variable (s : D.Survivor)

theorem routeCurve_inj_of_ne (h : D.faceLabel s.val ≠ D.faceLabel (D.pair s.val)) :
    Set.InjOn (D.routeCurve s) (Set.Icc 0 (D.routeDuration s)) := by
  intro t ht u hu eq
  exact ((D.routeCurve_eq_iff s ht hu).mp eq).resolve_right (fun e => h e.1)

/-- The initial endpoint can be kept even when the route closes. -/
theorem routeCurve_half_open : Set.InjOn (D.routeCurve s) (Set.Ico 0 (D.routeDuration s)) := by
  intro t ht u hu eq
  rcases (D.routeCurve_eq_iff s ⟨ht.1,ht.2.le⟩ ⟨hu.1,hu.2.le⟩).mp eq with e|⟨_,⟨_,h⟩|⟨h,_⟩⟩
  · exact e
  · exact (hu.2.ne h).elim
  exact (ht.2.ne h).elim

def atCenterTime (q : D.SignedFace) (t : ℝ) : Prop :=
  (t = 0 ∧ q = D.faceLabel s.val) ∨
  (t = D.routeDuration s ∧ q = D.faceLabel (D.pair s.val))

theorem routeCurve_center (q : D.SignedFace) {t : ℝ} (ht : t ∈ Set.Icc 0 (D.routeDuration s)) :
    D.routeCurve s t = D.pagePoint (.inr q) ↔ D.atCenterTime s q t := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (D.routeDuration s) := ⟨le_rfl,(D.routeDuration_pos s).le⟩
  have hn : D.routeDuration s ∈ Set.Icc 0 (D.routeDuration s) := ⟨(D.routeDuration_pos s).le,le_rfl⟩
  constructor
  · intro e
    have hc : D.hasCenter s q := by
      apply (D.image_vertex s (.inr q)).mp
      rw [← D.routeCurve_image]
      exact ⟨t,ht,e⟩
    rcases hc with rfl|rfl
    · rcases (D.routeCurve_eq_iff s ht h0).mp (e.trans (D.routeCurve_ends s).1.symm) with
        h|⟨same,⟨h,_⟩|⟨h,_⟩⟩
      · exact .inl ⟨h,rfl⟩
      · exact .inl ⟨h,rfl⟩
      exact .inr ⟨h,same⟩
    rcases (D.routeCurve_eq_iff s ht hn).mp (e.trans (D.routeCurve_ends s).2.symm) with
      h|⟨same,⟨h,_⟩|⟨h,_⟩⟩
    · exact .inr ⟨h,rfl⟩
    · exact .inl ⟨h,same.symm⟩
    exact .inr ⟨h,rfl⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact (D.routeCurve_ends s).1
  exact (D.routeCurve_ends s).2

theorem routeCurve_intersection (v : D.Survivor) (ne : s ≠ v) (p : ℝ × ℝ) :
    p ∈ D.routeCurve s '' Set.Icc 0 (D.routeDuration s) ∧
    p ∈ D.routeCurve v '' Set.Icc 0 (D.routeDuration v) ↔
    ∃ q : D.SignedFace, D.hasCenter s q ∧ D.hasCenter v q ∧ p = D.pagePoint (.inr q) := by
  rw [D.routeCurve_image,D.routeCurve_image]
  exact D.surviving_chains.2.2.2.2.1 s v ne p

theorem routeCurve_between (v : D.Survivor) (ne : s ≠ v) {t u : ℝ}
    (ht : t ∈ Set.Icc 0 (D.routeDuration s)) (hu : u ∈ Set.Icc 0 (D.routeDuration v)) :
    D.routeCurve s t = D.routeCurve v u ↔
    ∃ q : D.SignedFace, D.atCenterTime s q t ∧ D.atCenterTime v q u := by
  constructor
  · intro eq
    obtain ⟨q,_,_,e⟩ := (D.routeCurve_intersection s v ne (D.routeCurve s t)).mp
      ⟨⟨t,ht,rfl⟩,⟨u,hu,eq.symm⟩⟩
    exact ⟨q,(D.routeCurve_center s q ht).mp e,(D.routeCurve_center v q hu).mp (eq.symm.trans e)⟩
  rintro ⟨q,h,k⟩
  exact ((D.routeCurve_center s q ht).mpr h).trans ((D.routeCurve_center v q hu).mpr k).symm

theorem empty_curves (h : IsEmpty D.Survivor) :
    (⋃ v : D.Survivor, D.routeCurve v '' Set.Icc 0 (D.routeDuration v)) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨v,_⟩ := Set.mem_iUnion.mp hp
  exact h.false v

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
