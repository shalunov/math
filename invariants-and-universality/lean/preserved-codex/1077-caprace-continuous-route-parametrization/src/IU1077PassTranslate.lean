import IU1077RouteTime
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

variable (s : D.Survivor)

/-- This parametrization uses global time on the kth closed interval. -/
def translatedPass (k : D.RouteIndex s) (t : ℝ) :=
  D.passCurve (D.routePass s k) (t - k.val)

theorem translatedPass_continuous (k : D.RouteIndex s) : Continuous (D.translatedPass s k) :=
  (D.passCurve_continuous (D.routePass s k)).comp (continuous_id.sub continuous_const)

theorem translatedPass_injective (k : D.RouteIndex s) :
    Function.Injective (D.translatedPass s k) := by
  intro t u h
  exact sub_left_injective (D.passCurve_injective (D.routePass s k) h)

theorem translatedPass_ends (k : D.RouteIndex s) :
    D.translatedPass s k k.val = D.pagePoint (D.routeAt s k.val) ∧
    D.translatedPass s k ((k.val : ℝ)+1) = D.pagePoint (D.routeAt s (k.val+1)) := by
  have ends := D.passCurve_ends (D.routePass s k)
  rw [(D.route_sequence s).2.2.2.2.2.2.2.2.1 k] at ends
  unfold translatedPass
  rw [sub_self,add_sub_cancel_left]
  exact ends

theorem translatedPass_image (k : D.RouteIndex s) :
    D.translatedPass s k '' D.passInterval s k = {p | D.OnPiece (D.routePiece s k) p} := by
  unfold routePiece
  rw [← D.passCurve_image]
  ext p
  constructor
  · rintro ⟨t,h,rfl⟩
    exact ⟨t-k.val,(D.passInterval_iff s k t).mp h,rfl⟩
  rintro ⟨u,h,rfl⟩
  refine ⟨k.val+u,D.passInterval_add s k h,?_⟩
  rw [translatedPass,add_sub_cancel_left]

theorem translatedPass_joint {i j : D.RouteIndex s} (h : i.val+1 = j.val) :
    D.translatedPass s i j.val = D.pagePoint (D.routeAt s j.val) ∧
    D.translatedPass s j j.val = D.pagePoint (D.routeAt s j.val) := by
  refine ⟨?_,(D.translatedPass_ends s j).1⟩
  rw [← h,Nat.cast_add_one]
  exact (D.translatedPass_ends s i).2

theorem translatedPass_agree {i j : D.RouteIndex s} {t : ℝ}
    (hi : t ∈ D.passInterval s i) (hj : t ∈ D.passInterval s j) :
    D.translatedPass s i t = D.translatedPass s j t := by
  rcases lt_trichotomy i j with lt|rfl|gt
  · obtain ⟨e,rfl⟩ := (D.passInterval_overlap s lt t).mp ⟨hi,hj⟩
    exact (D.translatedPass_joint s e).1.trans (D.translatedPass_joint s e).2.symm
  · rfl
  obtain ⟨e,rfl⟩ := (D.passInterval_overlap s gt t).mp ⟨hj,hi⟩
  exact (D.translatedPass_joint s e).2.trans (D.translatedPass_joint s e).1.symm

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
