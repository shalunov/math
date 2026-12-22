module
public import StrictTropicalPatch15
@[expose] public section
noncomputable section
open Set Filter Topology Module
namespace EAC.ResultI.StrictCone
variable {d n : ℕ} {W : Set (Point n)}

/-- The concrete data at a monomial corner. Only continuity and
nonvanishing at the one boundary point are needed for its unit factors.
I is indexed by torus coordinates, J by boundary parameters. -/
def MonomialCorner (W : Set (Point n)) (C : Rows n d) :=
  ∃ u : Vec d → Vec n, ContinuousAt u 0 ∧ Torus (u 0) ∧
    ∀ᶠ t in 𝓝 (0 : Vec d), Torus t →
      ∃ p ∈ W, p.2 = u t * monMap C t

/-- Every strictly signed real rate in all the boundary variables,
including incommensurable rates, gives a literal tropical vector. -/
theorem corner_realizes_rates (wn : W.Nonempty) (tor : ∀ p ∈ W, Torus p.2) {C : Rows n d}
    (corner : MonomialCorner W C) (v : Fin d → ℝ) (neg : ∀ j, v j < 0) :
    realRows C v ∈ Trop W := by
  classical
  obtain ⟨u,uc,un,near⟩ := corner
  let k (m : ℕ) : ℝ := m+1
  have kp (m) : 0 < k m := by dsimp [k]; positivity
  have top : Tendsto k atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  let t (m : ℕ) : Vec d := fun j => (Real.exp (k m*v j) : ℝ)
  have tn (m) : Torus (t m) := fun j => Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have lim : Tendsto t atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have hl := Real.tendsto_exp_atBot.comp (top.atTop_mul_const_of_neg (neg j))
    simpa only [t,Function.comp_def,Complex.ofReal_zero,Pi.zero_apply] using
      (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.comp hl
  have types : ∀ᶠ m : ℕ in atTop, ∃ p ∈ W, p.2 = u (t m) * monMap C (t m) :=
    (lim.eventually near).mono fun m h => h (tn m)
  obtain ⟨p₀,h₀⟩ := wn
  let good (m : ℕ) := ∃ p ∈ W, p.2 = u (t m) * monMap C (t m)
  let p (m : ℕ) := if h : good m then h.choose else p₀
  have inside (m) : p m ∈ W := by
    by_cases h : good m
    · simpa [p,h] using h.choose_spec.1
    · simpa [p,h] using h₀
  have eq : ∀ᶠ m : ℕ in atTop, (p m).2 = u (t m) * monMap C (t m) :=
    types.mono (fun m (h : good m) => by simpa [p,h] using h.choose_spec.2)
  have scale := tendsto_inv_atTop_zero.comp top
  apply log_limit p inside (fun m => tor _ (inside m)) (fun m => (k m)⁻¹)
    (fun m => inv_pos.mpr (kp m)) scale (realRows C v)
  apply tendsto_pi_nhds.mpr
  intro i
  have tu : Tendsto (fun m => u (t m) i) atTop (𝓝 (u 0 i)) :=
    (continuous_apply i).continuousAt.tendsto.comp (uc.tendsto.comp lim)
  have logu := (Real.continuousAt_log (norm_ne_zero_iff.mpr (un i))).tendsto.comp tu.norm
  have hu := (scale.mul logu).add_const (realRows C v i)
  rw [zero_mul,zero_add] at hu
  apply hu.congr'
  filter_upwards [eq,tu.eventually_ne (un i)] with m hm hn
  change (k m)⁻¹ * Real.log ‖u (t m) i‖ + realRows C v i = (k m)⁻¹ * Real.log ‖(p m).2 i‖
  rw [hm,Pi.mul_apply,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hn)
    (norm_ne_zero_iff.mpr (mon_torus C (tn m) i))]
  change _ = (k m)⁻¹ * (Real.log ‖u (t m) i‖ + Real.log ‖chi (C i) (t m)‖)
  rw [log_chi _ _ (tn m)]
  have tv : logvec (t m) = k m • v := by
    funext j
    change Real.log ‖((Real.exp (k m*v j) : ℝ):ℂ)‖ = k m*v j
    rw [Complex.norm_of_nonneg (Real.exp_pos _).le,Real.log_exp]
  rw [tv,wt_smul,realRows_coord]
  field_simp [(kp m).ne']

/-- The order vectors of a full-rank corner span an actual integral regular
flat in the tropicalization using all original Laurent equations. -/
theorem corner_regular_flat {W : Set (Point (d+2))} (wn : W.Nonempty)
    (tor : ∀ p ∈ W, Torus p.2) (dim : ¬AtLeast W Prod.snd (d+1))
    {C : Rows (d+2) d} (corner : MonomialCorner W C) (inj : Function.Injective (realRows C)) :
    ∃ A : Rows 2 (d+2), Indep A ∧ (RegularFlat W A).Nonempty ∧
      (realRows A).ker = (realRows C).range := by
  let U := {v : Fin d → ℝ | ∀ j, v j < 0}
  have op : IsOpen U := by
    have e : U = ⋂ j : Fin d, {v : Fin d → ℝ | v j < 0} := by ext; simp [U]
    rw [e]; exact isOpen_iInter_of_finite (fun j => isOpen_lt (continuous_apply j) continuous_const)
  apply top_flat_of_patch dim (realRows C) inj U op ⟨fun _ => -1,fun _ => by norm_num⟩
  exact corner_realizes_rates wn tor corner

end EAC.ResultI.StrictCone
end
