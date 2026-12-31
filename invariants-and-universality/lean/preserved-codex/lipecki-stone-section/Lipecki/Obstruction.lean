import Lipecki.Dual
open Set Filter Topology
noncomputable section
namespace Lipecki
open MeasureTheory TopologicalSpace

theorem charge_ext {Z : Type*} [TopologicalSpace Z] {μ ν : Charge Z}
    (h : ∀ f : C(Z,ℝ), μ f = ν f) : μ = ν := by
  apply WeakDual.toStrongDual.injective
  exact ContinuousLinearMap.ext h

theorem unique_positive {ν : Charge S} {n : ℕ} (v : Positive ν)
    (e : Extends p (dirac (point n)) ν) : ν = dirac (atom n) := by
  let U : Clopens X := ⟨_,isolated n⟩
  let H := (flag U).comp p
  have mass : ν 1 = 1 := e.mass
  have atN : ν H = 1 := (e U).trans (flag_one (U:=U) rfl)
  have upper (f : C(S,ℝ)) : ν f ≤ f (atom n) := by
    obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn ⟨atom n,mem_univ _⟩ f.continuous.continuousOn
    let bound := f (atom n) • H + f z • (1 - H)
    have le (s : S) : f s ≤ bound s := by
      simp only [bound,H,ContinuousMap.add_apply,ContinuousMap.smul_apply,
        ContinuousMap.sub_apply,ContinuousMap.one_apply,ContinuousMap.comp_apply,smul_eq_mul]
      by_cases h : p s = point n
      · rw [flag_one (U:=U) h, unique_fiber h]
        simp
      rw [flag_zero (U:=U) h]
      simp only [mul_zero,sub_zero,mul_one,zero_add]
      exact hz (mem_univ _)
    have t := v.mono (g:=bound) le
    simpa only [bound,map_add,map_smul,map_sub,atN,mass,smul_eq_mul,mul_one,sub_self,mul_zero,
      add_zero] using t
  apply charge_ext
  intro f
  apply le_antisymm (upper f)
  have t := upper (-f)
  rw [map_neg,ContinuousMap.neg_apply,neg_le_neg_iff] at t
  exact t

theorem point_lift_iff (n : ℕ) (ν : Charge S) :
    Positive ν ∧ Extends p (dirac (point n)) ν ↔ ν = dirac (atom n) := by
  refine ⟨fun h => unique_positive h.1 h.2,?_⟩
  rintro rfl
  exact ⟨dirac_positive _,fun _ => rfl⟩

theorem no_convergent_lifts (ν : ℕ → Charge S)
    (v : ∀ n, Positive (ν n)) (e : ∀ n, Extends p (dirac (point n)) (ν n)) :
    ¬∃ l : ℝ, Tendsto (fun n => ν n evenTest) atTop (𝓝 l) := by
  have h (n : ℕ) : ν n = dirac (atom n) := unique_positive (v n) (e n)
  rintro ⟨l,t⟩
  have a : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 l) := by
    simpa only [Function.comp_def,h,dirac_apply,evenTest_even] using t.comp (index_limit true)
  have b : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 l) := by
    simpa only [Function.comp_def,h,dirac_apply,evenTest_odd] using t.comp (index_limit false)
  exact one_ne_zero ((tendsto_nhds_unique tendsto_const_nhds a).trans
    (tendsto_nhds_unique b tendsto_const_nhds))

/-- Even continuity at the single limiting Dirac law is too much. Positivity
and extension are imposed only on the isolated Dirac laws. -/
theorem no_simultaneous (T : Charge X → Charge S)
    (v : ∀ n, Positive (T (dirac (point n))))
    (e : ∀ n, Extends p (dirac (point n)) (T (dirac (point n)))) :
    ¬ContinuousAt T (dirac infinity) := by
  intro h
  apply no_convergent_lifts _ v e
  exact ⟨_,((WeakDual.eval_continuous evenTest).tendsto _).comp (h.tendsto.comp dirac_limit)⟩

/-- Negative answer to the question following Lipecki (2013), Prop. 4.6.
The positivity and agreement conditions alone preclude a weak-star continuous
operator, even when agreement is required just on clopens. -/
theorem lipecki_negative :
    ¬∃ T : Charge X →L[ℝ] Charge S, ∀ μ, Positive μ → Positive (T μ) ∧ Extends p μ (T μ) := by
  rintro ⟨T,v⟩
  exact no_simultaneous T (fun n => (v _ (dirac_positive _)).1)
    (fun n => (v _ (dirac_positive _)).2) T.continuous.continuousAt

theorem no_nonlinear :
    ¬∃ T : C(Charge X, Charge S), ∀ μ, Positive μ → IsLift p μ (T μ) := by
  rintro ⟨T,v⟩
  exact no_simultaneous T (fun n => (v _ (dirac_positive _)).1)
    (fun n => (v _ (dirac_positive _)).extends) T.continuous.continuousAt

end Lipecki
