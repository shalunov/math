import IU1077CurveCenters
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem pass_parametrization (b : D.Pass) :
    Continuous (D.passCurve b) ∧
    Set.InjOn (D.passCurve b) (Set.Icc 0 1) ∧
    D.passCurve b 0 = D.pagePoint (D.passEnds b).1 ∧
    D.passCurve b 1 = D.pagePoint (D.passEnds b).2 ∧
    D.passCurve b '' Set.Icc 0 1 = {p | D.OnPiece b.1 p} :=
  ⟨D.passCurve_continuous b,(D.passCurve_injective b).injOn,
    (D.passCurve_ends b).1,(D.passCurve_ends b).2,D.passCurve_image b⟩

/-- A single curve for a given oriented survivor. Each pass has one unit of
time, with agreement at closed joints and only the indicated endpoint exception. -/
theorem route_parametrization (s : D.Survivor) :
    let N := D.routeDuration s
    let γ := D.routeCurve s
    N = (((D.routeOcc s).length + 1 : ℕ) : ℝ) ∧
    0 < N ∧
    Set.Icc 0 N = ⋃ k : D.RouteIndex s, D.passInterval s k ∧
    (∀ i j : D.RouteIndex s, i < j → ∀ t : ℝ,
      t ∈ D.passInterval s i ∧ t ∈ D.passInterval s j ↔
      i.val+1 = j.val ∧ t = (j.val : ℝ)) ∧
    (∀ k : D.RouteIndex s,
      (∀ u ∈ Set.Icc (0 : ℝ) 1, γ (k.val + u) = D.passCurve (D.routePass s k) u) ∧
      γ k.val = D.pagePoint (D.routeAt s k.val) ∧
      γ ((k.val : ℝ)+1) = D.pagePoint (D.routeAt s (k.val+1)) ∧
      γ '' D.passInterval s k = {p | D.OnPiece (D.routePiece s k) p}) ∧
    ContinuousOn γ (Set.Icc 0 N) ∧
    γ '' Set.Icc 0 N = D.routeImage s ∧
    γ 0 = D.pagePoint (.inr (D.faceLabel s.val)) ∧
    γ N = D.pagePoint (.inr (D.faceLabel (D.pair s.val))) ∧
    (∀ t ∈ Set.Icc 0 N, ∀ u ∈ Set.Icc 0 N, γ t = γ u ↔
      t = u ∨ (D.faceLabel s.val = D.faceLabel (D.pair s.val) ∧
       ((t = 0 ∧ u = N) ∨ (t = N ∧ u = 0)))) := by
  refine ⟨?_,D.routeDuration_pos s,D.passInterval_cover s,fun _ _ h => D.passInterval_overlap s h,
    fun k => ⟨fun _ hu => D.routeCurve_restrict s k hu,(D.routeCurve_pass_ends s k).1,
      (D.routeCurve_pass_ends s k).2,D.routeCurve_block_image s k⟩,
    D.routeCurve_continuous s,D.routeCurve_image s,(D.routeCurve_ends s).1,
    (D.routeCurve_ends s).2,fun _ ht _ hu => D.routeCurve_eq_iff s ht hu⟩
  rw [routeDuration,Nat.cast_add_one]

/-- Different survivors meet precisely at endpoint times for common signed
centers. An empty survivor type contributes no points. -/
theorem surviving_curves :
    (∀ s v : D.Survivor, s ≠ v → ∀ p : ℝ × ℝ,
      p ∈ D.routeCurve s '' Set.Icc 0 (D.routeDuration s) ∧
      p ∈ D.routeCurve v '' Set.Icc 0 (D.routeDuration v) ↔
      ∃ q : D.SignedFace, D.hasCenter s q ∧ D.hasCenter v q ∧ p = D.pagePoint (.inr q)) ∧
    (∀ s v : D.Survivor, s ≠ v → ∀ t ∈ Set.Icc 0 (D.routeDuration s),
      ∀ u ∈ Set.Icc 0 (D.routeDuration v), D.routeCurve s t = D.routeCurve v u ↔
      ∃ q : D.SignedFace, D.atCenterTime s q t ∧ D.atCenterTime v q u) ∧
    (IsEmpty D.Address → IsEmpty D.Survivor) ∧
    (IsEmpty D.Survivor →
      (⋃ s : D.Survivor, D.routeCurve s '' Set.Icc 0 (D.routeDuration s)) = ∅) :=
  ⟨D.routeCurve_intersection,fun s v ne _ ht _ hu => D.routeCurve_between s v ne ht hu,
   fun h => (D.no_survivors h).1,D.empty_curves⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
