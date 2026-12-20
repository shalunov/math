module

public import SKOscillatorContact
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section


noncomputable section
open Set
open scoped Topology
namespace SK
open WardSpectral

abbrev R102HalfLag (β : ℝ) := {t : ℝ // t ∈ Icc (0:ℝ) (β/2)}

def r102CenteredCoshMode (β w : ℝ) : C(R102HalfLag β,ℝ) :=
  ⟨fun t=>Real.cosh (w*(β/2-t.val)),Real.continuous_cosh.comp
    (continuous_const.mul (continuous_const.sub continuous_subtype_val))⟩

private theorem r102CenteredCoshMode_mul (β w v : ℝ) :
    r102CenteredCoshMode β w*r102CenteredCoshMode β v =
      (1/2:ℝ) • (r102CenteredCoshMode β (w+v)+r102CenteredCoshMode β (w-v)) := by
  ext t
  let y := β/2-t.val
  change Real.cosh (w*y)*Real.cosh (v*y) =
    (1/2)*(Real.cosh ((w+v)*y)+Real.cosh ((w-v)*y))
  rw [add_mul,sub_mul,Real.cosh_add,Real.cosh_sub]
  ring

private theorem r102CenteredCoshMode_zero (β : ℝ) : r102CenteredCoshMode β 0=1 := by
  ext t
  change Real.cosh (0*(β/2-t.val))=1
  simp

def r102CoshSpan (β : ℝ) := Submodule.span ℝ (range (r102CenteredCoshMode β))

private theorem r102CoshSpan_base (β w : ℝ) : r102CenteredCoshMode β w∈r102CoshSpan β :=
  Submodule.subset_span ⟨w,rfl⟩

theorem r102CoshSpan_mul (β : ℝ) {f g : C(R102HalfLag β,ℝ)}
    (hf : f∈r102CoshSpan β) (hg : g∈r102CoshSpan β) : f*g∈r102CoshSpan β := by
  induction hf,hg using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    rw [r102CenteredCoshMode_mul]
    exact (r102CoshSpan β).smul_mem _ ((r102CoshSpan β).add_mem
      (r102CoshSpan_base β _) (r102CoshSpan_base β _))
  | zero_left x h => simp only [zero_mul]; exact (r102CoshSpan β).zero_mem
  | zero_right x h => simp only [mul_zero]; exact (r102CoshSpan β).zero_mem
  | add_left x y z hx hy hz h1 h2 =>
    rw [add_mul]; exact (r102CoshSpan β).add_mem h1 h2
  | add_right x y z hx hy hz h1 h2 =>
    rw [mul_add]; exact (r102CoshSpan β).add_mem h1 h2
  | smul_left c x y hx hy h => rw [smul_mul_assoc]; exact (r102CoshSpan β).smul_mem c h
  | smul_right c x y hx hy h => rw [mul_smul_comm]; exact (r102CoshSpan β).smul_mem c h

def r102HalfCoshTestAlgebra (β : ℝ) : Subalgebra ℝ C(R102HalfLag β,ℝ) where
  carrier := r102CoshSpan β
  mul_mem' := r102CoshSpan_mul β
  add_mem' := (r102CoshSpan β).add_mem
  algebraMap_mem' c := by
    have u := (r102CoshSpan β).smul_mem c (r102CoshSpan_base β 0)
    rw [r102CenteredCoshMode_zero,Algebra.smul_def,mul_one] at u
    exact u

theorem r102_half_cosh_test_algebra_dense (β : ℝ) :
    (r102HalfCoshTestAlgebra β).topologicalClosure=⊤ := by
  let _ : CompactSpace (R102HalfLag β) := isCompact_iff_compactSpace.mp isCompact_Icc
  apply ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
  intro x y hxy
  refine ⟨r102CenteredCoshMode β 1,⟨_,r102CoshSpan_base β 1,rfl⟩,?_⟩
  have bx : 0≤β/2-x.val := sub_nonneg.mpr x.property.2
  have byy : 0≤β/2-y.val := sub_nonneg.mpr y.property.2
  intro he
  change Real.cosh (1*(β/2-x.val)) = Real.cosh (1*(β/2-y.val)) at he
  simp only [one_mul] at he
  have h := StrictMonoOn.injOn Real.cosh_strictMonoOn bx byy he
  exact hxy (Subtype.ext (by linarith only [h]))

def r102HalfFoldedMode (β w : ℝ) : C(R102HalfLag β,ℝ) :=
  (Real.cosh (w*β/2))⁻¹ • r102CenteredCoshMode β w

/-- Literal normalization of the folded spin test on the closed half circle. -/
theorem r102_half_folded_mode_matches_thermal (β w : ℝ) (t : R102HalfLag β) :
    r102HalfFoldedMode β w t = thermal β t.val w := by
  change (Real.cosh (w*β/2))⁻¹ * Real.cosh (w*(β/2-t.val)) =
    (Real.exp (-t.val*w)+Real.exp (-(β-t.val)*w))/(1+Real.exp (-β*w))
  have hs : Real.cosh (w*β/2)≠0 := (Real.cosh_pos _).ne'
  have he : Real.exp (-w*β/2)≠0 := (Real.exp_pos _).ne'
  have hp : 1+Real.exp (-β*w)≠0 := by positivity
  have h4 : Real.cosh (w*(β/2-t.val))* (2*Real.exp (-w*β/2)) =
      Real.exp (-t.val*w)+Real.exp (-(β-t.val)*w) := by
    rw [Real.cosh_eq]
    calc
      _ = Real.exp (w*(β/2-t.val))*Real.exp (-w*β/2)+
          Real.exp (-(w*(β/2-t.val)))*Real.exp (-w*β/2) := by ring
      _ = _ := by
        rw [← Real.exp_add,← Real.exp_add]
        congr 1 <;> congr 1 <;> ring
  have h5 : Real.cosh (w*β/2)*(2*Real.exp (-w*β/2)) = 1+Real.exp (-β*w) := by
    rw [Real.cosh_eq]
    calc
      _ = Real.exp (w*β/2)*Real.exp (-w*β/2)+
          Real.exp (-(w*β/2))*Real.exp (-w*β/2) := by ring
      _ = _ := by
        rw [← Real.exp_add,← Real.exp_add,show w*β/2+-w*β/2=0 by ring,Real.exp_zero]
        congr 2; ring
  rw [←h4,←h5]
  field_simp

/-- There is no invisible even lag direction: uniform density of the
linear span of the actual normalized oscillator tests.  Frequency zero
here is the continuous test equal to one, not a physical zero-mode probe. -/
theorem r102_half_folded_test_span_dense (β : ℝ) :
    Dense (Submodule.span ℝ (range (r102HalfFoldedMode β)) : Set C(R102HalfLag β,ℝ)) := by
  have e : Submodule.span ℝ (range (r102HalfFoldedMode β)) = r102CoshSpan β := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨w,rfl⟩
      exact (r102CoshSpan β).smul_mem _ (r102CoshSpan_base β w)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨w,rfl⟩
      have h := (Submodule.span ℝ (range (r102HalfFoldedMode β))).smul_mem
        (Real.cosh (w*β/2)) (Submodule.subset_span ⟨w,rfl⟩)
      rw [r102HalfFoldedMode,smul_smul,mul_inv_cancel₀ (Real.cosh_pos _).ne',one_smul] at h
      exact h
  rw [e,dense_iff_closure_eq]
  change ((r102HalfCoshTestAlgebra β).topologicalClosure : Set C(R102HalfLag β,ℝ))=Set.univ
  rw [r102_half_cosh_test_algebra_dense]
  exact rfl

#print axioms SK.r102_half_cosh_test_algebra_dense
#print axioms SK.r102_half_folded_mode_matches_thermal
#print axioms SK.r102_half_folded_test_span_dense
end SK

