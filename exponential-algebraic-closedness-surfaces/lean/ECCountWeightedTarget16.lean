module
public import NativeChartInput14
public import ECCountOnlyWeighted16
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Path

/-- A counterexample to the full original result forces a two-scale contact
on the genuine additive surface. There is no unsolved ordinary or relative
alternative. No count is asserted on charts with a missing geometric input. -/
theorem native_weighted_obstruction (hn:¬Target):
    ∃(n:ℕ),0<n ∧ ∃(V:Set (Point n))(R:Point n→Prop)(f:(Coord n→ℂ)→ℂ),
      Surface V ∧ Strict V ∧ Request V R ∧ Principal V R f ∧
      (∃h:WeightedContact V,h.onBase) ∧ ¬Served V R ∧ NoWeightedEstimate V R:=by
  obtain ⟨n,hn,V,s,R,req,no,f,hp,branches⟩:=
    (Geo.resultI_failure_iff.mp hn).resolve_left (parent12 native_chartInput)
  cases branches with
  | parent_curve e _ _ =>exact (e.2 s.2.2.1).elim
  | @specialization k A _ low hm hv hf hc lo hi _ =>
    exact (no (relative rows_ax period_signs native_chartInput hp hm.1.1 hv hf hc
      (relative_of_components Relative.relativeComponents n k V A R f s low hm req hp hv hf hc lo hi))).elim
  | scaling _ st _ _ =>
    rcases StrictCone.OrdLift16.original_strict_cases s st req hp with win|h
    · obtain ⟨w⟩:=win
      exact (no (w.lift (.of_forall (Normal14.window_regular s.1.1 s.1.2.1
        (Normal14.regular_open s.1.1 s.1.2.1 s.2.1) w)))).elim
    · exact ⟨n,hn,V,R,f,s,st,req,hp,h,no,fun _ _ cnt=>no (count_serves cnt)⟩

/-- The weighted proof can use any faithful two-scale contact chosen for the
surface; it need not count on every contact or manufacture an ordinary window. -/
theorem native_target_of_weighted_count (finish:∀{n:ℕ}{V:Set (Point n)}{R:Point n→Prop}
    {f:(Coord n→ℂ)→ℂ},0<n→Surface V→Strict V→Request V R→Principal V R f→
    (∃h:WeightedContact V,h.onBase)→¬NoWeightedEstimate V R):Target:=by
  by_contra fail
  obtain ⟨_,hn,_,_,_,s,st,q,p,h,_,no⟩:=native_weighted_obstruction fail
  exact finish hn s st q p h no

theorem native_target_of_weighted_served (finish:∀{n:ℕ}{V:Set (Point n)}{R:Point n→Prop}
    {f:(Coord n→ℂ)→ℂ},0<n→Surface V→Strict V→Request V R→Principal V R f→
    (∃h:WeightedContact V,h.onBase)→Served V R):Target:=by
  by_contra fail
  obtain ⟨_,hn,_,_,_,s,st,q,p,h,no,_⟩:=native_weighted_obstruction fail
  exact no (finish hn s st q p h)
end EAC.ResultI.Count.HP.Path
end

