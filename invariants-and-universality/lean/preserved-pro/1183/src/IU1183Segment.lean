module
public import IU1183SqueezeRay
import all IU1183Localized
import Mathlib.Topology.Order.Compact
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000
namespace Vertical
open Squeeze

/-- Uniform control along the compact interval over each individual
point. No lower bound independent of the point is required. -/
theorem segment_control {A : Type u} [MetricSpace A]
    (R : Set (A × A)) (hR : ∀ x, R ∈ 𝓝 (x,x))
    (f : A × unitInterval → A) (cf : Continuous f) :
    ∃ d : A → ℝ, Continuous d ∧ (∀ z, 0 < d z) ∧
      ∀ z p q : A, ∀ s t w : unitInterval,
        dist z p < d z → dist z q < d z →
        |s.val - t.val| < 6 * d z → |s.val - w.val| < 6 * d z →
        (f (p,t),f (q,w)) ∈ R := by
  let S := Prod.map f f ⁻¹' R
  have hs (x) : S ∈ 𝓝 (x,x) := (cf.prodMap cf).continuousAt (hR (f x))
  obtain ⟨r,cr,pr,close⟩ := move_radius S hs
  let g (z : A) (s : unitInterval) := r (z,s)
  let B (z : A) := g z '' univ
  have cg (z : A) : Continuous (g z) := cr.comp (continuous_const.prodMk continuous_id)
  have cb (z : A) : IsCompact (B z) := isCompact_univ.image (cg z)
  have cd : Continuous (fun z => sInf (B z)) :=
    IsCompact.continuous_sInf (f := g) isCompact_univ cr
  have hp (z : A) : 0 < sInf (B z) := by
    obtain ⟨t,_,eq⟩ := (cb z).sInf_mem (Set.univ_nonempty.image (g z))
    rw [← eq]
    exact pr _
  refine ⟨fun z => sInf (B z) / 2,cd.div_const _,fun z => half_pos (hp z),?_⟩
  intro z p q s t w a b c d
  have h : sInf (B z) ≤ r (z,s) := csInf_le (cb z).bddBelow ⟨s,mem_univ _,rfl⟩
  have h1 (x : A) (u : unitInterval) (hx : dist z x < sInf (B z) / 2)
      (hu : |s.val-u.val| < 6 * (sInf (B z)/2)) :
      dist (z,s) (x,u) < 3 * r (z,s) := by
    change max (dist z x) (dist s.val u.val) < 3 * r (z,s)
    rw [Real.dist_eq]
    exact max_lt (by linarith [hp z]) (by linarith)
  exact close (z,s) (p,t) (q,w) (h1 p t a c) (h1 q w b d)

#print axioms segment_control
end Vertical
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

