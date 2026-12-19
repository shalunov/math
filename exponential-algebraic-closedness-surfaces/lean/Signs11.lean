module
public import Project11
@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI.Count.HP.Path.RealSigns

def plane : Params (ℝ × ℝ) where
  test f := ∃ Q : PlanePoly, ∀ t y : ℝ, eval (pt t y) Q = (f (t,y) : ℂ)
  const c := ⟨C c,fun _ _ => eval_C _⟩
  add := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,fun t y => by rw [map_add,hp,hq,Complex.ofReal_add]⟩
  mul := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p*q,fun t y => by rw [map_mul,hp,hq,Complex.ofReal_mul]⟩

theorem plane_inputs : Inputs planeVars plane id := by
  rintro _ (rfl | rfl)
  · exact ⟨⟨X false,fun _ _ => by rw [eval_X]; rfl⟩,plane.const 0⟩
  exact ⟨⟨X true,fun _ _ => by rw [eval_X]; rfl⟩,plane.const 0⟩

theorem finite_tests {P : ℝ × ℝ → Prop} (h : Semi plane P) :
    ∃ s : Finset PlanePoly,
      (∀ Q ∈ s, Q ≠ 0 ∧ ∀ t y, (eval (pt t y) Q).im = 0) ∧
      ∀ t y z : ℝ, (∀ Q ∈ s, (0 < Signed Q t y ↔ 0 < Signed Q t z)) →
        (P (t,y) ↔ P (t,z)) := by
  classical
  induction h with
  | @pos f hf =>
    obtain ⟨Q,hQ⟩ := hf
    have e (t y : ℝ) : Signed Q t y = f (t,y) := by rw [Signed,hQ,Complex.ofReal_re]
    by_cases hz : Q = 0
    · refine ⟨∅,by simp,fun t y z _ => ?_⟩
      change 0 < f (t,y) ↔ 0 < f (t,z)
      rw [← e,← e,hz]
      simp [Signed]
    refine ⟨{Q},?_,?_⟩
    · simpa only [Finset.mem_singleton,forall_eq] using
        (show Q ≠ 0 ∧ ∀ t y, (eval (pt t y) Q).im = 0 from
          ⟨hz,fun t y => by rw [hQ,Complex.ofReal_im]⟩)
    intro t y z same
    simpa only [e] using same Q (Finset.mem_singleton_self Q)
  | neg _ ih =>
    obtain ⟨s,hs,hg⟩ := ih
    exact ⟨s,hs,fun t y z same => not_congr (hg t y z same)⟩
  | conj _ _ i j =>
    obtain ⟨s,hs,hg⟩ := i
    obtain ⟨u,hu,hf⟩ := j
    refine ⟨s ∪ u,fun Q hQ => (Finset.mem_union.mp hQ).elim (hs Q) (hu Q),?_⟩
    intro t y z same
    exact and_congr (hg t y z (fun q hq => same q (Finset.mem_union_left _ hq)))
      (hf t y z (fun q hq => same q (Finset.mem_union_right _ hq)))

theorem graph (proj : ScalarProjection) : GraphSigns := by
  intro f hf _
  obtain ⟨s,hs,h⟩ := finite_tests (eliminate proj hf plane id plane_inputs)
  refine ⟨s,hs,?_⟩
  intro t ht y same
  exact ((h t (f t) y (fun q hq => (same q hq).1)).mp ⟨ht,rfl⟩).2.symm

theorem parent_of_projection (charts : ChartInput) (proj : ScalarProjection) : ¬ Geo.Parent9 :=
  parent11 charts (graph proj)

theorem conditional_of_projection (charts : ChartInput) (proj : ScalarProjection)
    (sp : RelativeGeometry) (win : StrictGeometry) : Target :=
  conditional11 charts (graph proj) sp win

end EAC.ResultI.Count.HP.Path.RealSigns
end
