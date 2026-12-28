module
public import CurveLiftDimension
public import CurveLiftFree
public import CurveLiftRotund

@[expose] public section
namespace EAC.CurveLift

/-- A point on the exponential graph in the auxiliary variety projects to
an exponential pair in the prescribed principal open. -/
theorem descend {n : ℕ} {V : Set (Point n)} {f : (Coord n → ℂ) → ℂ} {x : Vec (n + 1)}
    (hx : graph x ∈ variety V f) : graph (Fin.tail x) ∈ V ∧ f (coords (graph (Fin.tail x))) ≠ 0 := by
  change base (graph x) ∈ V ∧ f (coords (base (graph x))) ≠ 0
  refine ⟨hx.1, fun hz => ?_⟩
  exact (hx.2.1 0) (hx.2.2.trans (by rw [hz, mul_zero]))

/-- One additional coordinate suffices to apply the additive-surface existence
theorem to any principal open of a variety whose additive image is a curve. -/
theorem density_of_existence (existsPoint : ExistenceTarget) : CurveTarget := by
  intro n _ V hV hd f hf hn
  have hc := closed hV.1 hf
  have hi := irred hV.1 hV.2.1 hf hn
  obtain ⟨x, hx⟩ := existsPoint (n + 1) (Nat.zero_lt_succ n) (variety V f)
    ⟨hc, hi, free hV hf hn, rotund hV hf hn hc hi⟩ (additive_bound hd.2)
  exact ⟨Fin.tail x, descend hx⟩

/-- The defining polynomial tests for a closed subset separate any omitted
point, reducing arbitrary closed exclusions to the principal-open criterion. -/
theorem outside_closed {n : ℕ} {V E : Set (Point n)} (dense : JointDense V)
    (hc : ClosedG V) (hE : ClosedG E) (proper : E ⊂ V) :
    ∃ x : Vec n, graph x ∈ V ∧ graph x ∉ E := by
  classical
  obtain ⟨p, hp, he⟩ := Set.exists_of_ssubset proper
  have h := mt (hE.2 p (hc.1 p hp)) he
  push Not at h
  obtain ⟨f, hf, hz, hne⟩ := h
  obtain ⟨x, hx, hfx⟩ := dense f hf ⟨p, hp, hne⟩
  exact ⟨x, hx, fun hxe => hfx (hz _ hxe)⟩

end EAC.CurveLift
end
