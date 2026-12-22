module
public import StrictConeProjection14

@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.StrictCone

private theorem ratio_small {I : Type} {l : Filter I} [l.NeBot] (f g : I → ℂ)
    (hf : ∀ j, f j ≠ 0) (hg : ∀ j, g j ≠ 0) (b : I → ℝ)
    (hb : ∀ᶠ j in l, 0 < b j) (h0 : Tendsto b l (𝓝 0))
    {L : ℝ} (hL : L < 0)
    (lim : Tendsto (fun j => b j * (Real.log ‖f j‖ - Real.log ‖g j‖)) l (𝓝 L)) :
    Tendsto (fun j => f j / g j) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h := h0.mul_const (Real.log ε)
  rw [zero_mul] at h
  filter_upwards [lim.eventually_lt h hL,hb] with j hj hp
  rw [dist_zero_right,norm_div]
  apply (Real.log_lt_log_iff (div_pos (norm_pos_iff.mpr (hf j)) (norm_pos_iff.mpr (hg j))) he).mp
  rw [Real.log_div (norm_ne_zero_iff.mpr (hf j)) (norm_ne_zero_iff.mpr (hg j))]
  exact lt_of_mul_lt_mul_left hj hp.le

/-- Two-scale alternative for an algebraic curve in the torus. A second
coordinate cannot have a nonzero leading logarithmic rate while the first
coordinate still escapes but has zero leading rate. The proof selects a
lexicographic maximum of the actual nonzero bivariate monomials. -/
theorem no_lex_escape {I : Type} {l : Filter I} [l.NeBot] (u v : I → ℂ)
    (un : ∀ j, u j ≠ 0) (vn : ∀ j, v j ≠ 0)
    (b : I → ℝ) (hb : ∀ j, 0 < b j) (zero : Tendsto b l (𝓝 0))
    (grow : Tendsto (fun j => Real.log ‖u j‖) l atTop)
    (ur : Tendsto (fun j => b j * Real.log ‖u j‖) l (𝓝 0))
    {L : ℝ} (vr : Tendsto (fun j => b j * Real.log ‖v j‖) l (𝓝 L)) (hL : L ≠ 0)
    {P : MvPolynomial (Fin 2) ℂ} (hn : P ≠ 0) (he : ∀ j, eval ![u j,v j] P = 0) : False := by
  classical
  let J := ↥P.support
  have : Nonempty J := (MvPolynomial.support_nonempty.mpr hn).to_subtype
  let d (a : J) : ℝ := (a.val 1 : ℝ) * L
  let F (a : J) (j : I) := P.coeff a.val * (u j ^ a.val 0 * v j ^ a.val 1)
  have pn (a : J) := mem_support_iff.mp a.property
  have nz (a : J) (j : I) : F a j ≠ 0 := mul_ne_zero (pn a)
    (mul_ne_zero (pow_ne_zero _ (un j)) (pow_ne_zero _ (vn j)))
  have logF (a : J) (j : I) : Real.log ‖F a j‖ = Real.log ‖P.coeff a.val‖ +
      ((a.val 0 : ℝ) * Real.log ‖u j‖ + (a.val 1 : ℝ) * Real.log ‖v j‖) := by
    unfold F
    rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (pn a))
      (norm_ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ (un j)) (pow_ne_zero _ (vn j)))),
      norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (pow_ne_zero _ (un j)))
      (norm_ne_zero_iff.mpr (pow_ne_zero _ (vn j)))]
    simp [norm_pow,Real.log_pow]
  have rate (a : J) : Tendsto (fun j => b j * Real.log ‖F a j‖) l (𝓝 (d a)) := by
    have ht := (zero.mul_const (Real.log ‖P.coeff a.val‖)).add
      ((ur.const_mul (a.val 0 : ℝ)).add (vr.const_mul (a.val 1 : ℝ)))
    simp only [zero_mul,mul_zero,zero_add] at ht
    apply ht.congr
    intro j
    rw [logF]
    ring
  obtain ⟨a,ha,hm⟩ := (Finset.univ : Finset J).exists_max_image d Finset.univ_nonempty
  let M := Finset.univ.filter (fun z : J => d z = d a)
  obtain ⟨i,hi,hh⟩ := M.exists_max_image (fun z => z.val 0) (show M.Nonempty from ⟨a,by simp [M]⟩)
  have ei := (Finset.mem_filter.mp hi).2
  have ratio (k : J) (hne : k ≠ i) : Tendsto (fun j => F k j / F i j) l (𝓝 0) := by
    by_cases eq : d k = d i
    · have e1 : k.val 1 = i.val 1 := by exact_mod_cast mul_right_cancel₀ hL eq
      have hle : k.val 0 ≤ i.val 0 := hh _ (Finset.mem_filter.mpr ⟨by simp,eq.trans ei⟩)
      have lt : k.val 0 < i.val 0 := lt_of_le_of_ne hle (by
        intro e0
        apply hne
        apply Subtype.ext
        ext x
        fin_cases x <;> assumption)
      let sc (j : I) := (Real.log ‖u j‖)⁻¹
      have sc0 : Tendsto sc l (𝓝 0) := tendsto_inv_atTop_zero.comp grow
      have pos : ∀ᶠ j in l, 0 < Real.log ‖u j‖ := grow.eventually_gt_atTop 0
      apply ratio_small _ _ (nz k) (nz i) sc (pos.mono fun j h => inv_pos.mpr h) sc0
        (show (k.val 0 : ℝ) - (i.val 0 : ℝ) < 0 from sub_neg.mpr (by exact_mod_cast lt))
      have lim := (sc0.mul_const (Real.log ‖P.coeff k.val‖ - Real.log ‖P.coeff i.val‖)).add_const
        ((k.val 0 : ℝ) - i.val 0)
      simp only [zero_mul,zero_add] at lim
      apply lim.congr'
      filter_upwards [pos] with j hj
      simp only [sc,logF,e1]
      field_simp
      ring
    · apply ratio_small _ _ (nz k) (nz i) b (Eventually.of_forall hb) zero
        (sub_neg.mpr (lt_of_le_of_ne (ei ▸ hm k (Finset.mem_univ k)) eq))
      apply ((rate k).sub (rate i)).congr
      intro j
      ring
  have total := tendsto_finsetSum (f := fun k j => F k j / F i j)
    (a := fun k => if k = i then (1 : ℂ) else 0) Finset.univ (x := l) (by
      intro k _
      split
      · subst k; simp [nz]
      · exact ratio k (by assumption))
  have sum0 (j : I) : ∑ k, F k j = 0 := by
    unfold F
    rw [Finset.sum_coe_sort P.support (fun a => P.coeff a * (u j ^ a 0 * v j ^ a 1))]
    have hz := he j
    rw [MvPolynomial.eval_eq'] at hz
    simpa [Fin.prod_univ_two] using hz
  have hsum : (fun j => ∑ k, F k j / F i j) = fun _ => 0 := by
    funext j
    rw [← Finset.sum_div,sum0,zero_div]
  rw [hsum] at total
  simp at total
  apply zero_ne_one (α := ℂ)
  apply total.trans
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

end EAC.ResultI.StrictCone
end
