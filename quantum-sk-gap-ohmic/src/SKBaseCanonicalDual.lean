module
public import SKCanonicalActualPressureLower
public import SKRingContact
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK
open SKPressureContact

/-- An actual one-site ring fixed point at a genuine Wick-equality
    mark yields a global supporting plane to the corrected original
    pressure. No physical pressure optimizer or selected bath is used. -/
theorem actual_ring_touch_global_tangent {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {X C : Kern} (ht : physicalF Γ β X=ringFree Γ β X)
    (hf : ringFixed Γ β X C) (Y : Kern) :
    inner ℝ (Y-X) C ≤ physicalF Γ β Y-physicalF Γ β X := by
  let F := physicalF Γ β
  let A := ringFree Γ β
  let V := X-Y
  have hD : HasDerivAt (fun t : ℝ=>A (X+t • V)) (inner ℝ V C) 0 := by
    have h := ring_deriv hg hb X V
    rw [hf V] at h
    exact h
  have lim : Tendsto (fun t : ℝ=>(A (X+t • V)-A X)/t) (𝓝[>] (0:ℝ)) (𝓝 (inner ℝ V C)) := by
    simpa only [zero_add,zero_smul,add_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using
      hD.tendsto_slope_zero_right
  have limlow : F X-F Y ≤ inner ℝ V C := by
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with t ht₀
    have ht₀' : 0<t := ht₀
    apply (le_div_iff₀ ht₀').mpr
    have cv := corrected_convex hg hb (physicalF_exact hg hb)
    have b := chord_back cv X Y ht₀'
    have u := contact_ring_upper hg hb (X+t • V)
    change F (X+t • V)≤A (X+t • V) at u
    change t*(F X-F Y)≤F (X+t • V)-F X at b
    have h : F X=A X := ht
    linarith only [b,u,h]
  change inner ℝ (Y-X) C≤F Y-F X
  rw [show V=X-Y from rfl,inner_sub_left] at limlow
  rw [inner_sub_left]
  linarith only [limlow]

theorem actual_ring_touch_dual_attainment {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {X C : Kern} (ht : physicalF Γ β X=ringFree Γ β X)
    (hf : ringFixed Γ β X C) :
    IsGreatest (dualValues (physicalF Γ β) C) (inner ℝ X C-ringFree Γ β X) := by
  refine ⟨⟨X,?_⟩,?_⟩
  · change inner ℝ X C-physicalF Γ β X=_
    rw [ht]
  · rintro _ ⟨Y,rfl⟩
    have h := actual_ring_touch_global_tangent hg hb ht hf Y
    rw [inner_sub_left,ht] at h
    change inner ℝ Y C-physicalF Γ β Y≤_
    linarith only [h]

/-- Centered excess is a genuine nonnegative dual deficit at the
    pressure-corrected canonical site. Its size, not its sign alone,
    controls the original unmarked pressure upper. -/
def actualBaseFenchelDefect (Γ β : ℝ) (C : Kern) (D : effDom (physicalF Γ β)) : ℝ :=
  physicalF Γ β (ringField β 1 C) + conj (physicalF Γ β) D -
    inner ℝ (ringField β 1 C) (D : Kern)

/-- Exact base pressure identity on every actual dual maximizer, without
    ever replacing an optimizer-dependent corrected pressure by ringFree. -/
theorem actual_amp_base_canonical_dual_defect {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (C : Kern) (ht : physicalF Γ β (ringField β 1 C)=ringFree Γ β (ringField β 1 C))
    (D : effDom (physicalF Γ β))
    (hD : dual (effDom (physicalF Γ β)) (conj (physicalF Γ β)) 0 (β^2/4) D =
      envelope β (physicalF Γ β) 0) :
    ampLimit Γ β 1 - (ringFree Γ β (ringField β 1 C)-circleScale β 1*‖C‖^2) =
      circleScale β 1*‖(D:Kern)-C‖^2 - actualBaseFenchelDefect Γ β C D := by
  let F := physicalF Γ β
  have p := marked_pressure_limit hg hb (physicalF_exact hg hb) 0
  change Tendsto (fun n=>ampPress n Γ β 1) atTop (𝓝 (envelope β F 0)) at p
  have e : ampLimit Γ β 1=envelope β F 0 := tendsto_nhds_unique (amp_converges hg hb one_pos) p
  have j := joint_defect (effDom F) (conj F) (0:Kern) (β^2/4) C D
  change dual (effDom F) (conj F) 0 (β^2/4) D - _ = _ at j
  rw [hD,← e] at j
  have hScale : circleScale β 1=β^2/4 := by simp [circleScale]
  have hShift : (0:Kern)+(2*(β^2/4)) • C=ringField β 1 C := by simp [hScale,ringField]
  change ampLimit Γ β 1 -
    ((inner ℝ ((0:Kern)+(2*(β^2/4)) • C) (D:Kern)-conj F D)-(β^2/4)*‖C‖^2) =
      (β^2/4)*‖(D:Kern)-C‖^2 at j
  rw [hShift] at j
  rw [hScale,actualBaseFenchelDefect,ht]
  linarith only [j]

/-- The exact original pressure upper can be discharged from one
    dual certificate at one genuine original maximizing diagonal.
    Any chosen original corrected physical mark is admissible as
    the test; no upper over all trial kernels and no global Wick
    equality are invoked here. -/
theorem actual_amp_one_upper_from_single_physical_dual_probe {Γ β : ℝ}
    (hg : 0≤Γ) (hb : 0<β) (C : Kern)
    (ht : physicalF Γ β (ringField β 1 C)=ringFree Γ β (ringField β 1 C))
    (D : effDom (physicalF Γ β))
    (hD : dual (effDom (physicalF Γ β)) (conj (physicalF Γ β)) 0 (β^2/4) D =
      envelope β (physicalF Γ β) 0)
    (Y : Kern)
    (hY : circleScale β 1*‖(D:Kern)-C‖^2 ≤
      inner ℝ (Y-ringField β 1 C) (D:Kern) -
        (physicalF Γ β Y-physicalF Γ β (ringField β 1 C))) :
    ampLimit Γ β 1 ≤ ringFree Γ β (ringField β 1 C)-circleScale β 1*‖C‖^2 := by
  have hy : inner ℝ Y (D:Kern)-physicalF Γ β Y ≤ conj (physicalF Γ β) D :=
    le_csSup D.property (Set.mem_range_self Y)
  have h : circleScale β 1*‖(D:Kern)-C‖^2≤actualBaseFenchelDefect Γ β C D := by
    rw [inner_sub_left] at hY
    unfold actualBaseFenchelDefect
    linarith only [hy,hY]
  have e := actual_amp_base_canonical_dual_defect hg hb C ht D hD
  linarith only [e,h]

end SK
end
end
#print axioms SK.actual_ring_touch_global_tangent
#print axioms SK.actual_ring_touch_dual_attainment
#print axioms SK.actual_amp_base_canonical_dual_defect
#print axioms SK.actual_amp_one_upper_from_single_physical_dual_probe
