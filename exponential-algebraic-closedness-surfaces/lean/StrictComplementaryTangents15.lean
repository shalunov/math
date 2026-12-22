module
public import StrictActualLogTangent15
@[expose] public section
noncomputable section
open Set Filter Topology Module MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone
open Normal14
variable {d : ℕ} {V W : Set (Point (d+2))} {R : Point (d+2) → Prop} {X : Set (Vec (d+2))}

/-- For a tested additive tangent plane the actual variety W has a
complementary logarithmic tangent simultaneously meeting the given request
and any countable collection of nonempty principal tests. -/
theorem generic_complementary_log_tangent (fib : FiberModel V R W) (H : Submodule ℂ (Vec (d+2)))
    (plane : finrank ℂ H=2) (ft : FiberTest W (H : Set (Vec (d+2))))
    {J:Type} [Countable J] (Q : J → MvPolynomial (Signals (d+2)) ℂ)
    (nz : ∀j,∃ w∈W,eval (signals w) (Q j)≠0) :
    ∃ w∈W,(∀j,eval (signals w) (Q j)≠0) ∧ R w ∧ LogTransverseAt W H w := by
  classical
  let n := d+2
  let (t:ℕ) : Countable (Rows t n) := inferInstanceAs (Countable (Fin t → Fin n → ℤ))
  let _ : Countable (MatrixTest n) := by unfold MatrixTest; infer_instance
  obtain ⟨P,pn,upper⟩ := slice_upper_countable_tests fib H plane ft
  have chart : ∃f,Principal W (AnalyticImmersionAt d W) f := by simpa using fibre_analytic_immersion_principal fib
  apply generic_inside_principal _ fib.good Q nz
  intro I inst T tn
  let L : I ⊕ MatrixTest n → MvPolynomial (Signals n) ℂ := Sum.elim T P
  have ln (j) : ∃w∈W,eval (signals w) (L j)≠0 := by cases j with | inl i => exact tn i | inr i => exact pn i
  have gen {Y:Type} [Countable Y] (F:Y → MvPolynomial (Signals n) ℂ)
      (fn : ∀j,∃ w∈W,eval (signals w) (F j)≠0) : ∃a∈W,(∀j,eval (signals a) (F j)≠0) ∧ True := by
    have dim : ¬AtLeast W Prod.snd (d+1) := by simpa using fib.codim.2
    obtain ⟨a,ha,checks,_⟩ := simultaneous_character_fibers fib.closed fib.irred dim F fn
    exact ⟨a,ha,checks,trivial⟩
  obtain ⟨a,ha,checks,ac,_⟩ := generic_inside_principal (G:=fun _=>True) gen chart L ln
  obtain ⟨w,hw,win,tg⟩ := transverse_on_chart fib.closed fib.fixed H a ha ac L checks
    (fun w hw all => logarithmic_slice_arc_constant (upper w (fun j=>all (.inr j))) (fib.closed.1 w hw))
  exact ⟨w,hw,fun j=>win (.inl j),tg⟩

/-- Joint geometric form: a genuine generic tangent of the ordinary
initial component and a genuine complementary logarithmic tangent of W,
with all dominance tests on the former and all extra nonvanishing
conditions on the latter. No isolated-arc or generic-fibre hypotheses. -/
theorem initial_and_logarithmic_tangents (fib : FiberModel V R W) (hx : InitialComponent V X)
    (ft : FiberTest W X) {J:Type} [Countable J] (Q : J → MvPolynomial (Signals (d+2)) ℂ)
    (nz : ∀j,∃w∈W,eval (signals w) (Q j)≠0) :
    ∃ (B : Rows 2 (d+2)) (t : Fin 2 → ℝ) (O : Set (Vec 2)) (s : Vec 2 → Vec (d+2)),
      IsOpen O ∧ imaginaryBase t ∈ O ∧ BranchOver X B O s ∧
      let H := chartTangent s (imaginaryBase t)
      finrank ℂ H=2 ∧ (∀ A : Rows 2 (d+2), Dominant X (addMap A) ↔ H.map (integralRows A) = ⊤) ∧
      ∃ w∈W,(∀j,eval (signals w) (Q j)≠0) ∧ R w ∧ LogTransverseAt W H w := by
  obtain ⟨B,t,O,s,op,hy,br,rk,_,_,all,th⟩ := fiber_test_on_tangent hx ft
  exact ⟨B,t,O,s,op,hy,br,rk,all,generic_complementary_log_tangent fib _ rk th Q nz⟩

end EAC.ResultI.StrictCone
end
