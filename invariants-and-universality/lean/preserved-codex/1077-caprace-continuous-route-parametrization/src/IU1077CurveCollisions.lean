import IU1077RouteCurve
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

variable (s : D.Survivor)

theorem routeCurve_pass_inj (k : D.RouteIndex s) :
    Set.InjOn (D.routeCurve s) (D.passInterval s k) := by
  intro t ht u hu eq
  rw [D.routeCurve_on s ht,D.routeCurve_on s hu] at eq
  exact D.translatedPass_injective s k eq

theorem routeCurve_piece {k : D.RouteIndex s} {t : ℝ} (h : t ∈ D.passInterval s k) :
    D.OnPiece (D.routePiece s k) (D.routeCurve s t) := by
  change D.routeCurve s t ∈ {p | D.OnPiece (D.routePiece s k) p}
  rw [← D.routeCurve_block_image]
  exact ⟨t,h,rfl⟩

/-- In the adjacent case both parameters are the same integer, regardless
of which closed interval was used to evaluate a boundary value. -/
theorem routeCurve_ordered {i j : D.RouteIndex s} (lt : i < j) {t u : ℝ}
    (ht : t ∈ D.passInterval s i) (hu : u ∈ D.passInterval s j)
    (eq : D.routeCurve s t = D.routeCurve s u) :
    (i.val+1 = j.val ∧ t = (j.val : ℝ) ∧ u = (j.val : ℝ)) ∨
    (i.val = 0 ∧ j.val = (D.routeOcc s).length ∧
      D.faceLabel s.val = D.faceLabel (D.pair s.val) ∧ t = 0 ∧ u = D.routeDuration s) := by
  have hit := (D.surviving_chains.2.2.2.1 s i j lt (D.routeCurve s t)).mp
    ⟨D.routeCurve_piece s ht,eq.symm ▸ D.routeCurve_piece s hu⟩
  rcases hit with ⟨adj,hp⟩|⟨first,last,same,hp⟩
  · have hji := ((D.passInterval_overlap s lt j.val).mpr ⟨adj,rfl⟩).1
    have e := hp.trans (D.routeCurve_pass_ends s j).1.symm
    exact .inl ⟨adj,D.routeCurve_pass_inj s i ht hji e,
      D.routeCurve_pass_inj s j hu (D.passInterval_start s j) (eq.symm.trans e)⟩
  have h0 : (0 : ℝ) ∈ D.passInterval s i := by
    simpa only [first,Nat.cast_zero] using D.passInterval_start s i
  have hn : D.routeDuration s ∈ D.passInterval s j := by
    simpa only [routeDuration,last] using D.passInterval_end s j
  have ep := (D.routeCurve_ends s).2
  rw [← same] at ep
  exact .inr ⟨first,last,same,
    D.routeCurve_pass_inj s i ht h0 (hp.trans (D.routeCurve_ends s).1.symm),
    D.routeCurve_pass_inj s j hu hn (eq.symm.trans (hp.trans ep.symm))⟩

theorem routeCurve_closes :
    D.routeCurve s 0 = D.routeCurve s (D.routeDuration s) ↔
    D.faceLabel s.val = D.faceLabel (D.pair s.val) := by
  rw [(D.routeCurve_ends s).1,(D.routeCurve_ends s).2,D.pagePoint_injective.eq_iff,Sum.inr.injEq]

theorem routeCurve_eq_iff {t u : ℝ} (ht : t ∈ Set.Icc 0 (D.routeDuration s))
    (hu : u ∈ Set.Icc 0 (D.routeDuration s)) :
    D.routeCurve s t = D.routeCurve s u ↔
    t = u ∨ (D.faceLabel s.val = D.faceLabel (D.pair s.val) ∧
      ((t = 0 ∧ u = D.routeDuration s) ∨ (t = D.routeDuration s ∧ u = 0))) := by
  constructor
  · intro eq
    rw [D.passInterval_cover,Set.mem_iUnion] at ht hu
    obtain ⟨i,hi⟩ := ht
    obtain ⟨j,hj⟩ := hu
    rcases lt_trichotomy i j with lt|rfl|gt
    · rcases D.routeCurve_ordered s lt hi hj eq with ⟨_,e,h⟩|⟨_,_,same,e,h⟩
      · exact .inl (e.trans h.symm)
      exact .inr ⟨same,.inl ⟨e,h⟩⟩
    · exact .inl (D.routeCurve_pass_inj s i hi hj eq)
    rcases D.routeCurve_ordered s gt hj hi eq.symm with ⟨_,e,h⟩|⟨_,_,same,e,h⟩
    · exact .inl (h.trans e.symm)
    exact .inr ⟨same,.inr ⟨h,e⟩⟩
  rintro (rfl|⟨same,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩)
  · rfl
  · exact (D.routeCurve_closes s).mpr same
  exact ((D.routeCurve_closes s).mpr same).symm

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
