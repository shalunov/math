module

public import SKSpectralDomain
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section


noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace lp Topology

namespace SK.PhysicalRenewal.Mehl
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Integrate the original spectral orbit on a pair of actual graph
coordinates, as a Bochner equality in the Hilbert space. Each coordinate
is just the scalar fundamental theorem; no differentiated infinite sum is
required. -/
theorem spectralOrbit_integral_of_graph (b : HilbertBasis I ℝ E) (ell : I→ℝ) {C : ℝ}
    (hC0 : 0≤C) (hC : ∀i,-C≤ell i) (u v : E)
    (hv : ∀i,b.repr v i=ell i*b.repr u i) {t : ℝ} (ht : 0≤t) :
    spectralOrbit b ell hC t u = u - ∫ s in 0..t, spectralOrbit b ell hC s v := by
  apply b.repr.injective
  apply lp.ext
  funext i
  let L : E →L[ℝ] ℝ := innerSL ℝ (b i)
  have hL (x : E) : L x = b.repr x i := (b.repr_apply_apply x i).symm
  simp only [←hL]
  have hV := spectralOrbit_continuous b ell hC0 hC v
  rw [map_sub,←L.intervalIntegral_comp_comm (hV.intervalIntegrable _ _),hL,hL,spectralOrbit_repr,max_eq_left ht]
  let g (s : ℝ) := Real.exp (-s*ell i)*b.repr u i
  let g' (s : ℝ) := -(Real.exp (-s*ell i)*(ell i*b.repr u i))
  have hg (s : ℝ) : HasDerivAt g (g' s) s := by
    have hl : HasDerivAt (fun r : ℝ => -r*ell i) (-ell i) s := by
      simpa using (((hasDerivAt_id s).neg).mul_const (ell i))
    have he : HasDerivAt g ((Real.exp (-s*ell i))*(-ell i)*b.repr u i) s :=
      hl.exp.mul_const (b.repr u i)
    apply he.congr_deriv
    unfold g'
    ring
  have hc : Continuous g' := by unfold g'; fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (show ContinuousOn g (Icc 0 t) from (by unfold g; fun_prop : Continuous g).continuousOn)
    (fun s _ => hg s) (hc.intervalIntegrable _ _)
  have he : (∫ s in 0..t, L (spectralOrbit b ell hC s v)) =
      ∫ s in 0..t, -(g' s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp only
    rw [hL,spectralOrbit_repr,max_eq_left hs.1,hv]
    simp [g']
  rw [he,intervalIntegral.integral_neg,hi]
  change g t=b.repr u i- -(g t-g 0)
  have hzero : g 0=b.repr u i := by simp [g]
  rw [hzero]
  ring

/-- Positive-time derivative on the actual graph. This is the genuine
strong Hilbert-space derivative needed for the interaction picture. -/
theorem spectralOrbit_hasDerivAt_of_graph (b : HilbertBasis I ℝ E) (ell : I→ℝ) {C : ℝ}
    (hC0 : 0≤C) (hC : ∀i,-C≤ell i) (u v : E)
    (hv : ∀i,b.repr v i=ell i*b.repr u i) {t : ℝ} (ht : 0<t) :
    HasDerivAt (fun s => spectralOrbit b ell hC s u) (-(spectralOrbit b ell hC t v)) t := by
  have hc := spectralOrbit_continuous b ell hC0 hC v
  have hd := (hasDerivAt_const t u).sub (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  simp only [zero_sub] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  change 0<s at hs
  exact spectralOrbit_integral_of_graph b ell hC0 hC u v hv hs.le

#print axioms spectralOrbit_integral_of_graph
#print axioms spectralOrbit_hasDerivAt_of_graph

end SK.PhysicalRenewal.Mehl
