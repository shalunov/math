module
public import StrictBankOpen14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {X : Set (Vec n)} {A : Rows 2 n}

theorem real_hit_makes_branch {J : Type} [Finite J] (hx : ClosedPrime X)
    {B : Set (Vec 2)} (op : IsOpen B) (co : IsPreconnected B) (s : J → Vec 2 → Vec n)
    (analytic : ∀ i, AnalyticOnNhd ℂ (s i) B)
    (distinct : ∀ y ∈ B, Function.Injective (fun i => s i y))
    (cover : ∀ x ∈ X, addMap A x ∈ B → ∃ i, s i (addMap A x) = x)
    {i : J} {t : Fin 2 → ℝ} (tin : imaginaryBase t ∈ B)
    (ev : ∀ᶠ v in 𝓝 t, s i (imaginaryBase v) ∈ X ∧ integralRows A (s i (imaginaryBase v)) = imaginaryBase v) :
    BranchOver X A B (s i) := by
  let F := integralRows A
  have actual (y : Vec 2) (hy : y ∈ B) : s i y ∈ X ∧ F (s i y) = y := by
    constructor
    · apply hx.2.1
      intro f pf vanish
      obtain ⟨P,hP⟩ := as_polynomial pf
      have an : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (s i z) P) B :=
        fun z hz => (polynomial_analytic P _).comp (analytic i z hz)
      have near := imaginary_identity_germ t (an (imaginaryBase t) tin)
        (ev.mono fun z hz => (hP _).symm.trans (vanish _ hz.1))
      exact (hP _).trans (an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const co tin near hy)
    · have an : AnalyticOnNhd ℂ (fun z => F (s i z)) B :=
        fun z hz => (F.toContinuousLinearMap.analyticAt _).comp (analytic i z hz)
      funext j
      let f (z : Vec 2) := F (s i z) j-z j
      have hf : AnalyticOnNhd ℂ f B := fun z hz =>
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).analyticAt _).comp
          (an z hz)).sub ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).analyticAt _)
      have near := imaginary_identity_germ t (hf _ tin) (ev.mono fun z h => sub_eq_zero.mpr (congrFun h.2 j))
      exact sub_eq_zero.mp (hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const co tin near hy)
  intro y hy
  refine ⟨analytic i y hy,(actual _ hy).1,(integralRows_apply A _).symm.trans (actual y hy).2,?_⟩
  have fy := (actual y hy).2
  have atB : ∀ᶠ x in 𝓝 (s i y), F x ∈ B :=
    F.toContinuousLinearMap.continuous.continuousAt.eventually (op.mem_nhds (fy.symm ▸ hy))
  have separation (j : J) : ∀ᶠ x in 𝓝 (s i y), s j (F x) = x → i=j := by
    by_cases same : i=j
    · exact .of_forall fun _ _ => same
    have ne : s j (F (s i y)) ≠ s i y := by rw [fy]; exact (distinct y hy).ne (Ne.symm same)
    have ct := ((analytic j _ (fy.symm ▸ hy)).continuousAt.comp
      F.toContinuousLinearMap.continuous.continuousAt).sub continuousAt_id
    have sep := ct.eventually_ne (sub_ne_zero.mpr ne)
    exact sep.mono fun _ h eq => (h (sub_eq_zero.mpr eq)).elim
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [atB,eventually_all.mpr separation] with x hB sep xin
  obtain ⟨j,hj⟩ := cover x xin ((integralRows_apply A x) ▸ hB)
  have eq : i=j := sep j ((integralRows_apply A x).symm ▸ hj)
  exact eq ▸ hj


end EAC.ResultI.StrictCone
end
