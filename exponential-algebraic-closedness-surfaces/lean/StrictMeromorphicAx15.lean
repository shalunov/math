module
public import StrictMeromorphicField15
public import Mathlib.Analysis.Complex.RealDeriv
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.StrictCone.Mero

theorem real_ray : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0<t from ht)))

/-- Local complex constants, including possible poles: derivative zero on
a punctured germ implies a constant meromorphic germ. Restrict to a short
real radius, apply the mean-value theorem there, and use isolated complex
zeros to recover the entire punctured complex germ. -/
theorem constants_exact (x : M) : D x = 0 ↔ ∃ c : ℂ, x = algebraMap ℂ M c := by
  constructor
  · intro hd
    obtain ⟨f,hf,he⟩ := x.property
    have zero : deriv f =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => 0) := by
      apply eq_germ.mp
      change draw (raw f) = 0
      rw [he]
      exact congrArg Subtype.val hd
    have smooth := real_ray.eventually (hf.eventually_analyticAt.and zero)
    obtain ⟨b,hb,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp smooth
    have hder (t : ℝ) (ht : t ∈ Ioo 0 b) : HasDerivAt (fun u : ℝ => f (u:ℂ)) 0 t := by
      have H := (sub ht).1.differentiableAt.hasDerivAt.comp_ofReal
      rwa [(sub ht).2] at H
    obtain ⟨c,hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (f := fun u : ℝ => f (u:ℂ))
      isPreconnected_Ioo (fun t ht => (hder t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hder t ht).deriv)
    have h := (hf.sub (MeromorphicAt.const c 0)).eventually_eq_zero_or_eventually_ne_zero
    rcases h with yes|no
    · refine ⟨c,Subtype.ext (he.symm.trans (eq_germ.mpr (yes.mono fun t ht => sub_eq_zero.mp ht)))⟩
    · have clash := (real_ray.eventually no).and (Ioo_mem_nhdsGT hb)
      obtain ⟨t,tn,tin⟩ := clash.exists
      exact (tn (sub_eq_zero.mpr (hc t tin))).elim
  · rintro ⟨c,rfl⟩
    exact diff_const c

theorem field_ax {n h : ℕ} (x y : Fin n → M) (hy : ∀ j, y j ≠ 0)
    (log : ∀ j, D (y j) = y j * D (x j))
    (lin : ∀ b : Row n, D (∑ j, (b j : M) * x j) = 0 → b = 0)
    (j : Fin n) (non : D (x j) ≠ 0) :
    ∃ t : Fin (n+1) → Coord n, AlgebraicIndependent ℂ (fun j => Sum.elim x y (t j)) := by
  apply complex_differential_ax (I := Unit) (fun _ => D) (by intro z; simpa using constants_exact z)
    x y hy (fun _ => log) (fun b h => lin b (h ())) (fun _ => j)
  exact linearIndependent_unique_iff.mpr (fun e => non (congrFun e ()))

end EAC.ResultI.StrictCone.Mero
end
