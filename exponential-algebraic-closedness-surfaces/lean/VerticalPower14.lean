module
public import Curve9
public import Mathlib.Analysis.Analytic.IteratedFDeriv
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Geo.VerticalPower14

/-- A scalar analytic section with the signed recut hypotheses supplies the
literal analytic profile, with the derivative tower made of actual derivatives. -/
theorem profile {r B : ℕ} {f : ℝ → ℝ}
    (hval : ∀ t ∈ Ioo (0:ℝ) 1, |f t| ≤ 1)
    (hder : ∀ t ∈ Ioo (0:ℝ) 2, |deriv f t| ≤ B)
    (han : ∀ t ∈ Ioo (0:ℝ) 2, AnalyticAt ℝ f t)
    (hmono : ∀ j, 2 ≤ j → j ≤ r →
      MonotoneOn (iteratedDeriv j f) (Ioo (0:ℝ) 2) ∨ AntitoneOn (iteratedDeriv j f) (Ioo (0:ℝ) 2)) :
    Profile r B (fun j => iteratedDeriv j f) := by
  refine ⟨?_,?_,?_,hmono⟩
  · simpa using hval
  · simpa using hder
  intro j _ t ht
  have hg : AnalyticAt ℝ (iteratedDeriv j f) t := by
    rw [iteratedDeriv_eq_iterate]
    exact (han t ht).iterated_deriv j
  rw [iteratedDeriv_succ]
  exact hg.differentiableAt.hasDerivAt

/-- The explicit power-chain recursion equals the true iterated derivative
on the entire open parameter interval; no mixed-jet witness is assumed. -/
theorem actual_flow {r B : ℕ} {D : ℕ → ℝ → ℝ} (h : Profile r B D)
    {k : ℕ} (hk : k ≤ r) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    iteratedDeriv k (fun z => D 0 (z^r)) t = flow r D k 0 0 t := by
  induction k generalizing t with
  | zero => simp [flow]
  | succ k ih =>
    have he : iteratedDeriv k (fun z => D 0 (z^r)) =ᶠ[𝓝 t] flow r D k 0 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
      exact ih (by omega) hz
    rw [iteratedDeriv_succ]
    exact he.deriv_eq.trans (flow_deriv h ht k 0 0 (by omega)).deriv

/-- One explicit vertical power, independent of the horizontal coordinate, the
family and its coefficients, bounds all genuine vertical derivatives to finite
order. The constant is selected before both the function and the horizontal point. -/
theorem actual_uniform {r : ℕ} (hr : 0 < r) (B : ℕ) :
    ∃ C : ℕ, ∀ H : ℝ → ℝ → ℝ,
      (∀ x ∈ Ioo (0:ℝ) 2, ∀ t ∈ Ioo (0:ℝ) 1, |H x t| ≤ 1) →
      (∀ x ∈ Ioo (0:ℝ) 2, ∀ t ∈ Ioo (0:ℝ) 2, |deriv (H x) t| ≤ B) →
      (∀ x ∈ Ioo (0:ℝ) 2, ∀ t ∈ Ioo (0:ℝ) 2, AnalyticAt ℝ (H x) t) →
      (∀ x ∈ Ioo (0:ℝ) 2, ∀ j, 2 ≤ j → j ≤ r →
        MonotoneOn (iteratedDeriv j (H x)) (Ioo (0:ℝ) 2) ∨
        AntitoneOn (iteratedDeriv j (H x)) (Ioo (0:ℝ) 2)) →
      ∀ x ∈ Ioo (0:ℝ) 2, ∀ j ≤ r, ∀ t ∈ Ioo (0:ℝ) 1,
        |iteratedDeriv j (fun z => H x (z^r)) t| ≤ C := by
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun i : Fin (r+1) => 1 + major r B i.val 0 0)
  refine ⟨C,?_⟩
  intro H hv hd ha hm x hx j hj t ht
  have h := profile (hv x hx) (hd x hx) (ha x hx) (hm x hx)
  have he := actual_flow h hj ht
  simp only [iteratedDeriv_zero] at he
  rw [he]
  have h' := hC (mem_range_self (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (r+1)))
  exact (full_bound h hr ht _ hj).trans (by exact_mod_cast h')

end EAC.ResultI.Count.HP.Geo.VerticalPower14
