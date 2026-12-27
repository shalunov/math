import IU1077PassTranslate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

variable (s : D.Survivor)

/-- Only values on [0,routeDuration] are used. At a joint either interval
gives the same value by translatedPass_agree. -/
def routeCurve (t : ℝ) : ℝ × ℝ := by
  classical
  exact if h : ∃ k, t ∈ D.passInterval s k then D.translatedPass s h.choose t else (0,0)

theorem routeCurve_on {k : D.RouteIndex s} {t : ℝ} (h : t ∈ D.passInterval s k) :
    D.routeCurve s t = D.translatedPass s k t := by
  have hex : ∃ i, t ∈ D.passInterval s i := ⟨k,h⟩
  rw [routeCurve,dite_eq_left hex]
  exact D.translatedPass_agree s hex.choose_spec h

theorem routeCurve_restrict (k : D.RouteIndex s) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    D.routeCurve s (k.val + u) = D.passCurve (D.routePass s k) u := by
  rw [D.routeCurve_on s (D.passInterval_add s k hu),translatedPass,add_sub_cancel_left]

theorem routeCurve_pass_ends (k : D.RouteIndex s) :
    D.routeCurve s k.val = D.pagePoint (D.routeAt s k.val) ∧
    D.routeCurve s ((k.val : ℝ)+1) = D.pagePoint (D.routeAt s (k.val+1)) := by
  rw [D.routeCurve_on s (D.passInterval_start s k),D.routeCurve_on s (D.passInterval_end s k)]
  exact D.translatedPass_ends s k

theorem routeCurve_ends :
    D.routeCurve s 0 = D.pagePoint (.inr (D.faceLabel s.val)) ∧
    D.routeCurve s (D.routeDuration s) = D.pagePoint (.inr (D.faceLabel (D.pair s.val))) := by
  constructor
  · simpa only [Fin.val_zero,Nat.cast_zero,D.route_first_vertex] using (D.routeCurve_pass_ends s 0).1
  simpa only [Fin.val_last,D.route_last_vertex,routeDuration] using
    (D.routeCurve_pass_ends s (Fin.last (D.routeOcc s).length)).2

theorem routeCurve_paste (A : Finset (D.RouteIndex s)) :
    IsClosed (⋃ k ∈ A, D.passInterval s k) ∧
    ContinuousOn (D.routeCurve s) (⋃ k ∈ A, D.passInterval s k) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert k A _ ih =>
    have hc : IsClosed (D.passInterval s k) := isClosed_Icc
    have hf : ContinuousOn (D.routeCurve s) (D.passInterval s k) :=
      (D.translatedPass_continuous s k).continuousOn.congr (fun _ h => D.routeCurve_on s h)
    rw [Finset.set_biUnion_insert]
    exact ⟨hc.union ih.1,hf.union_of_isClosed ih.2 hc ih.1⟩

theorem routeCurve_continuous :
    ContinuousOn (D.routeCurve s) (Set.Icc 0 (D.routeDuration s)) := by
  rw [D.passInterval_cover]
  simpa using (D.routeCurve_paste s Finset.univ).2

theorem routeCurve_block_image (k : D.RouteIndex s) :
    D.routeCurve s '' D.passInterval s k = {p | D.OnPiece (D.routePiece s k) p} := by
  rw [← D.translatedPass_image]
  exact Set.EqOn.image_eq (fun _ h => D.routeCurve_on s h)

theorem routeCurve_image :
    D.routeCurve s '' Set.Icc 0 (D.routeDuration s) = D.routeImage s := by
  rw [D.passInterval_cover,Set.image_iUnion]
  exact congrArg Set.iUnion (funext (D.routeCurve_block_image s))

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
