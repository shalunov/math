import IU1077ArcCurve
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem spokePoint_continuous (a : D.Address) : Continuous (D.spokePoint a) := by
  unfold spokePoint
  simp only [div_eq_mul_inv]
  exact (((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)).prodMk
    ((continuous_id.sub continuous_const).mul continuous_const)

def pieceCurve : D.PagePiece → ℝ → ℝ × ℝ
  | .inl e => D.arcCurve e
  | .inr (.inl e) => D.arcCurve e
  | .inr (.inr a) => D.spokePoint a

theorem pieceCurve_continuous (e : D.PagePiece) : Continuous (D.pieceCurve e) := by
  rcases e with e|e|a
  · exact D.arcCurve_continuous e
  · exact D.arcCurve_continuous e
  exact D.spokePoint_continuous a

theorem pieceCurve_injective (e : D.PagePiece) : Function.Injective (D.pieceCurve e) := by
  rcases e with e|e|a
  · exact D.arcCurve_injective e
  · exact D.arcCurve_injective e
  exact D.spoke_injective a

theorem pieceCurve_ends (e : D.PagePiece) :
    D.pieceCurve e 0 = D.pagePoint (D.pageEnds e).1 ∧
    D.pieceCurve e 1 = D.pagePoint (D.pageEnds e).2 := by
  rcases e with e|e|a
  · exact D.arcCurve_ends e
  · exact D.arcCurve_ends e
  exact D.spoke_ends a

theorem pieceCurve_image (e : D.PagePiece) (p : ℝ × ℝ) :
    p ∈ D.pieceCurve e '' Set.Icc 0 1 ↔ D.OnPiece e p := by
  rcases e with e|e|a
  · exact D.arcCurve_image e p
  · exact D.arcCurve_image e p
  constructor
  · rintro ⟨t,⟨hl,hr⟩,eq⟩
    exact ⟨t,hl,hr,eq.symm⟩
  rintro ⟨t,hl,hr,eq⟩
  exact ⟨t,⟨hl,hr⟩,eq.symm⟩

/-- The bit of the given pass fixes the direction on its own unit interval. -/
def passCurve (b : D.Pass) (t : ℝ) := D.pieceCurve b.1 (if b.2 then t else 1-t)

theorem passCurve_continuous (b : D.Pass) : Continuous (D.passCurve b) := by
  rcases b with ⟨e,_|_⟩
  · exact (D.pieceCurve_continuous e).comp (continuous_const.sub continuous_id)
  exact D.pieceCurve_continuous e

theorem passCurve_injective (b : D.Pass) : Function.Injective (D.passCurve b) := by
  intro t u h
  have e := D.pieceCurve_injective b.1 h
  cases hb : b.2 <;> simp [hb] at e <;> exact e

theorem passCurve_ends (b : D.Pass) :
    D.passCurve b 0 = D.pagePoint (D.passEnds b).1 ∧
    D.passCurve b 1 = D.pagePoint (D.passEnds b).2 := by
  rcases b with ⟨e,_|_⟩
  · simpa [passCurve,passEnds] using (D.pieceCurve_ends e).symm
  exact D.pieceCurve_ends e

theorem passCurve_image (b : D.Pass) : D.passCurve b '' Set.Icc 0 1 =
    {p | D.OnPiece b.1 p} := by
  ext p
  change p ∈ D.passCurve b '' Set.Icc 0 1 ↔ D.OnPiece b.1 p
  rw [← D.pieceCurve_image]
  rcases b with ⟨e,_|_⟩
  · constructor
    · rintro ⟨t,⟨hl,hr⟩,rfl⟩
      exact ⟨1-t,⟨by linarith,by linarith⟩,rfl⟩
    rintro ⟨t,⟨hl,hr⟩,rfl⟩
    refine ⟨1-t,⟨by linarith,by linarith⟩,?_⟩
    change D.pieceCurve e (1-(1-t)) = D.pieceCurve e t
    rw [sub_sub_cancel]
  rfl

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
