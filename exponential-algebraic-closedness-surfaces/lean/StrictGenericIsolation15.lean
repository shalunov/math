module
public import StrictArcExclusion15
public import StrictImmersedSlice15
@[expose] public section
noncomputable section
open Set Filter Topology Module MvPolynomial
namespace EAC.ResultI.StrictCone
open Normal14
variable {d : ℕ} {V W : Set (Point (d+2))} {X : Set (Vec (d+2))} {R : Point (d+2) → Prop}

def ArcIsolatedAt (W : Set (Point (d+2))) (H : Submodule ℂ (Vec (d+2))) (w : Point (d+2)) :=
  ∀ (x : ℂ → Vec (d+2)), (∀ j, AnalyticAt ℂ (fun t => x t j) 0) →
    (∀ᶠ t in 𝓝 (0:ℂ), x t-x 0 ∈ H) →
    (∀ᶠ t in 𝓝 (0:ℂ), Mero.moved w (x 0) (x t) ∈ W) → x =ᶠ[𝓝 (0:ℂ)] (fun _ => x 0)

/-- The actual points of BOTH original varieties are selected together.
The additive point has the genuine generic tangent, while at the chosen
toric point every logarithmic analytic curve in its translate is locally
constant. No dependencies on chart-counting or residual analytic geometry. -/
theorem generic_tangent_and_log_isolation (fib : FiberModel V R W) (hx : InitialComponent V X)
    (ft : FiberTest W X) {J : Type} [Countable J]
    (Q : J → MvPolynomial (Signals (d+2)) ℂ) (nz : ∀ i, ∃ w ∈ W, eval (signals w) (Q i) ≠ 0) :
    ∃ (B : Rows 2 (d+2)) (t : Fin 2 → ℝ) (O : Set (Vec 2)) (s : Vec 2 → Vec (d+2)),
      IsOpen O ∧ imaginaryBase t ∈ O ∧ BranchOver X B O s ∧
      let H := chartTangent s (imaginaryBase t)
      finrank ℂ H = 2 ∧ (∀ A : Rows 2 (d+2), Dominant X (addMap A) ↔ H.map (integralRows A) = ⊤) ∧
      ∃ w ∈ W, (∀ j, eval (signals w) (Q j) ≠ 0) ∧ R w ∧ ImmersionAt d W w ∧ ArcIsolatedAt W H w := by
  obtain ⟨B,t,O,s,op,hy,br,rk,span,rad,all,th⟩ := fiber_test_on_tangent hx ft
  obtain ⟨w,hw,g,req,immer,upper⟩ := simultaneous_immersed_slice fib _ rk th Q nz
  exact ⟨B,t,O,s,op,hy,br,rk,all,w,hw,g,req,immer,logarithmic_slice_arc_constant upper (fib.closed.1 w hw)⟩

end EAC.ResultI.StrictCone
end
