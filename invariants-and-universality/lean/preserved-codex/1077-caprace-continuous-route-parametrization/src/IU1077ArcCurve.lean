import IU1077RouteReadback
import Mathlib.Topology.Algebra.Ring.Real
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Read the sorted arc from left to right on the original page. -/
def arcCurve {c : Hue} (e : D.PageArc c) (t : ℝ) : ℝ × ℝ :=
  let X := D.posX e.val.1 + t * (D.posX e.val.2 - D.posX e.val.1)
  (X, pageSign c (D.arcHeight e X))

theorem arcCurve_continuous {c : Hue} (e : D.PageArc c) : Continuous (D.arcCurve e) := by
  let X := fun t : ℝ => D.posX e.val.1 + t * (D.posX e.val.2 - D.posX e.val.1)
  have hx : Continuous X := continuous_const.add (continuous_id.mul continuous_const)
  have hy : Continuous (fun t => D.arcHeight e (X t)) :=
    (hx.sub continuous_const).mul (continuous_const.sub hx)
  have hs : Continuous (pageSign c) := by
    cases c
    · exact continuous_id
    exact continuous_id.neg
  exact hx.prodMk (hs.comp hy)

theorem arcCurve_injective {c : Hue} (e : D.PageArc c) :
    Function.Injective (D.arcCurve e) := by
  intro t u eq
  have hp := sub_pos.mpr (D.posX_lt e.property.1)
  exact mul_right_cancel₀ hp.ne' (add_left_cancel (congrArg Prod.fst eq))

theorem arcCurve_ends {c : Hue} (e : D.PageArc c) :
    D.arcCurve e 0 = D.pagePoint (.inl e.val.1) ∧
    D.arcCurve e 1 = D.pagePoint (.inl e.val.2) := by
  cases c <;> simp [arcCurve,arcHeight,pageSign,pagePoint]

theorem arcCurve_image {c : Hue} (e : D.PageArc c) (p : ℝ × ℝ) :
    p ∈ D.arcCurve e '' Set.Icc 0 1 ↔ D.OnArc e p := by
  let a := D.posX e.val.1
  let b := D.posX e.val.2
  have hp : 0 < b - a := sub_pos.mpr (D.posX_lt e.property.1)
  constructor
  · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
    refine ⟨?_,?_,rfl⟩
    · change a ≤ a + t * (b - a)
      exact le_add_of_nonneg_right (mul_nonneg ht hp.le)
    change a + t * (b - a) ≤ b
    linarith only [mul_nonneg (sub_nonneg.mpr ht') hp.le]
  rintro ⟨hl,hr,hy⟩
  let t := (p.1 - a) / (b - a)
  have hx : a + t * (b - a) = p.1 := by
    dsimp only [t]
    rw [div_mul_cancel₀ _ hp.ne',add_sub_cancel]
  refine ⟨t,⟨div_nonneg (sub_nonneg.mpr hl) hp.le,
    (div_le_one hp).mpr (sub_le_sub hr le_rfl)⟩,Prod.ext hx ?_⟩
  change pageSign c (D.arcHeight e (a + t * (b - a))) = p.2
  rw [hx,hy]

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
