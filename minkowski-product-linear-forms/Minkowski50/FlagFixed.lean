module

public import Minkowski50.FlagField

@[expose] public section

open Real Filter Topology Finset Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Flags
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*}

open scoped Classical
set_option linter.unusedSectionVars false
variable {d k : ℕ}

lemma no_field {C : ℝ} (hc : 0 ≤ C) (f : E → E) (hf : Continuous f)
    (hb : ∀ x ∈ closedBall (0 : E) (C+1), 0 < ‖f x‖ ∧ -C*‖f x‖ ≤ ⟪x,f x⟫) : False := by
  let D := closedBall (0 : E) (C+1)
  have hd : 0 ≤ C+1 := by linarith
  let g := fun x : D => (-(C+1)/‖f x‖) • f x
  have hmf (x : D) : g x ∈ D := by
    unfold D g
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,
      abs_of_nonneg hd,abs_of_nonneg (norm_nonneg _),div_mul_cancel₀ _ (hb _ x.2).1.ne']
  have hg : Continuous g := by
    have hcf := hf.comp (continuous_subtype_val (p:=fun x => x ∈ D))
    exact (continuous_const.div hcf.norm (fun x => (hb _ x.2).1.ne')).smul hcf
  obtain ⟨x,hx⟩ := brouwer_fixed_point D (convex_closedBall _ _) (isCompact_closedBall _ _)
    (nonempty_closedBall.mpr hd) ⟨fun x => ⟨g x,hmf x⟩, hg.subtype_mk hmf⟩
  have he : (-(C+1)/‖f x‖) • f x = (x:E) := congrArg Subtype.val hx
  have he' := congrArg (fun z => ⟪z,f x⟫) he
  change ⟪(-(C+1)/‖f x‖) • f x,f x⟫ = ⟪(x:E),f x⟫ at he'
  obtain ⟨hp,hl⟩ := hb x x.2
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,←mul_assoc,div_mul_cancel₀ _ hp.ne'] at he'
  linarith only [he',hp,hl]

/-- A finite-alphabet flag cover of this type must miss a point. -/
theorem gap (A : Blocker ι E d) : ∃ x : E, ∀ i, x ∉ A.cut i := by
  by_contra! h
  obtain ⟨G⟩ := picks A d
  obtain ⟨K,hk,hw⟩ := pos_uniform G.P
  obtain ⟨U,hU⟩ := (isCompact_closedBall (0 : E) (G.C*K+1)).elim_finite_subcover
    A.cut A.opened (fun x _ => Set.mem_iUnion.mpr (h x))
  apply no_field (mul_nonneg G.c0 hk) _ (field_cont A U G)
  intro x hx
  exact field_bounds A U G K hk hw (by simpa using hU hx)

end Inhomogeneous.Flags
end
