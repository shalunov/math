module
public import SKBaseCanonicalDual

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK
open SKPressureContact

/-- A strictly controlled canonical-ring radial increment excludes an
    original pressure-maximizing diagonal different from C. This only
    tests a radial mark at a genuine original maximizer. It makes no
    global annealed comparison and preserves the exact original model. -/
theorem actual_amp_one_base_optimizer_no_local_escape {Γ β : ℝ}
    (hg : 0≤Γ) (hb : 0<β) (C : Kern)
    (ht : physicalF Γ β (ringField β 1 C)=ringFree Γ β (ringField β 1 C))
    (D : effDom (physicalF Γ β))
    (hD : dual (effDom (physicalF Γ β)) (conj (physicalF Γ β)) 0 (β^2/4) D =
      envelope β (physicalF Γ β) 0)
    {δ : ℝ} (hδ : 0<δ)
    (hRad :
      let a := circleScale β 1
      let X := ringField β 1 C
      let Δ := (D:Kern)-C
      let U := (2*a) • Δ
      ringFree Γ β (X+U)-ringFree Γ β X-inner ℝ U C≤(a-δ)*‖Δ‖^2) :
    (D:Kern)=C ∧
      ampLimit Γ β 1=ringFree Γ β (ringField β 1 C)-circleScale β 1*‖C‖^2 := by
  let a := circleScale β 1
  let F := physicalF Γ β
  let A := ringFree Γ β
  let X := ringField β 1 C
  let Δ := (D:Kern)-C
  let U := (2*a) • Δ
  let Y := X+U
  change A Y-A X-inner ℝ U C≤(a-δ)*‖Δ‖^2 at hRad
  have uh := contact_ring_upper hg hb Y
  change F Y≤A Y at uh
  have hx : F X=A X := ht
  have hF : F Y-F X-inner ℝ U C≤(a-δ)*‖Δ‖^2 := by linarith only [hRad,uh,hx]
  have aY : inner ℝ U (D:Kern)-inner ℝ U C=2*a*‖Δ‖^2 := by
    rw [← inner_sub_right]
    change inner ℝ ((2*a) • Δ) Δ=_
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
  have hcap : (a+δ)*‖Δ‖^2 ≤
      inner ℝ (Y-X) (D:Kern)-(F Y-F X) := by
    have eY : Y-X=U := by unfold Y; rw [add_sub_cancel_left]
    rw [eY]
    linarith only [hF,aY]
  have hdual : inner ℝ Y (D:Kern)-F Y ≤ conj F D := le_csSup D.property (Set.mem_range_self Y)
  have he : (a+δ)*‖Δ‖^2 ≤ actualBaseFenchelDefect Γ β C D := by
    rw [inner_sub_left] at hcap
    unfold actualBaseFenchelDefect
    change _ ≤ F X+conj F D-inner ℝ X (D:Kern)
    linarith only [hcap,hdual]
  have hi := actual_amp_base_canonical_dual_defect hg hb C ht D hD
  have hl := actual_amp_one_lower_of_ring_touch hg hb C ht.ge
  have hd : δ*‖Δ‖^2≤0 := by
    change ampLimit Γ β 1-(A X-a*‖C‖^2)=a*‖Δ‖^2-actualBaseFenchelDefect Γ β C D at hi
    change A X-a*‖C‖^2≤ampLimit Γ β 1 at hl
    linarith only [hi,hl,he]
  have hz : Δ=0 := by
    by_contra hn
    exact (not_lt_of_ge hd) (mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hn)))
  have eC : (D:Kern)=C := sub_eq_zero.mp hz
  change ampLimit Γ β 1-(A X-a*‖C‖^2)=a*‖Δ‖^2-actualBaseFenchelDefect Γ β C D at hi
  change A X-a*‖C‖^2≤ampLimit Γ β 1 at hl
  simp [hz] at hi he
  exact ⟨eC,le_antisymm (by linarith only [hi,he]) hl⟩

end SK
end
end
#print axioms SK.actual_amp_one_base_optimizer_no_local_escape
