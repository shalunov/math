module
public import StrictTropFlatCover14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
variable {n d : ℕ} {K : Type} [Field K] [Algebra ℂ K]

/-- Multiplying independent coordinates by separately prescribed nonzero
base-field constants preserves their algebraic independence. -/
theorem rescale_independent {a : Fin d → K} (ha : AlgebraicIndependent ℂ a)
    (r : Fin d → ℂ) (hr : ∀ j, r j ≠ 0) :
    AlgebraicIndependent ℂ (fun j => a j / algebraMap ℂ K (r j)) := by
  let ψ (b : Fin d → ℂ) := aeval (R := ℂ) (fun j => C (b j) * MvPolynomial.X j)
  have cmp : (ψ r).comp (ψ (fun j => (r j)⁻¹)) = AlgHom.id ℂ (MvPolynomial (Fin d) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [ψ,AlgHom.comp_apply,aeval_X,map_mul,aeval_C,AlgHom.id_apply]
    change C ((r j)⁻¹) * (C (r j) * X j) = X j
    rw [← mul_assoc,← C.map_mul,inv_mul_cancel₀ (hr j),map_one,one_mul]
  have inj : Function.Injective (ψ (fun j => (r j)⁻¹)) := by
    intro P Q eq
    have h := congrArg (ψ r) eq
    simpa only [← AlgHom.comp_apply,cmp,AlgHom.id_apply] using h
  have e : (aeval a).comp (ψ (fun j => (r j)⁻¹)) =
      aeval (R := ℂ) (fun j => a j / algebraMap ℂ K (r j)) := by
    ext j; simp [ψ,div_eq_mul_inv,mul_comm]
  apply algebraicIndependent_iff_injective_aeval.mpr
  rw [← e]
  exact (algebraicIndependent_iff_injective_aeval.mp ha).comp inj

/-- A dominant tuple of characters/signals realizes all prescribed countably
many independent coordinate scalings, up to one fixed coordinatewise torus
factor chosen before the scale index. -/
theorem signal_scaling {W : Set (Point n)} (hc : ClosedG W)
    {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]
    {q : (Point n → ℂ) →ₐ[ℂ] K} (hq : Generic W q) (s : Fin d → Signals n)
    (ind : AlgebraicIndependent ℂ (fun j => values q (s j))) (r : ℕ → Fin d → ℂ)
    (nz : ∀ m j, r m j ≠ 0) :
    ∃ c : Fin d → ℂ, ∀ m, ∃ p ∈ W, ∀ j, signals p (s j) = c j * r m j := by
  classical
  obtain ⟨D,hD,record⟩ := record_equations hq signals
  let D' := D ∪ range (fun p : ℕ × Fin d => r p.1 p.2)
  have hD' : D'.Countable := hD.union (countable_range _)
  obtain ⟨c,mv⟩ := fixed_vec (K := K) d D' hD'
  refine ⟨c,?_⟩
  intro m
  obtain ⟨e,hfix,hmove⟩ := mv _ (rescale_independent ind (r m) (nz m))
  obtain ⟨p,hp⟩ := (specialized_irred hc (record e (fun z hz => hfix z (.inl hz)))).1
  refine ⟨p,hp.1,fun j => ?_⟩
  have fix : e (r m j) = algebraMap ℂ K (r m j) := hfix _ (.inr ⟨(m,j),rfl⟩)
  have he : e (c j * r m j) = values q (s j) := by
    rw [map_mul,hmove,fix,div_mul_cancel₀ _ ((map_ne_zero (algebraMap ℂ K)).mpr (nz m j))]
  have hh := hp.2 (MvPolynomial.X (s j) - C (c j*r m j))
    (by simp only [map_sub,eval₂Hom_X',eval₂Hom_C,he,values,sub_self])
  simpa only [map_sub,eval_X,eval_C,sub_eq_zero] using hh

/-- For every desired vector of growth rates on a dominant coordinate
projection, the original toric fibre contains points with exactly those
logarithmic rates and one fixed additive offset for the whole sequence. -/
theorem prescribed_log_coordinates {W : Set (Point n)} (hc : ClosedG W) (hir : Irred W)
    (s : Fin d ↪ Fin n) (dom : Dominant W (fun p j => p.2 (s j))) (v : Fin d → ℝ) :
    ∃ c : Fin d → ℝ, ∃ p : ℕ → Point n, (∀ m, p m ∈ W) ∧
      ∀ m j, logvec (p m).2 (s j) = c j + (m:ℝ)*v j := by
  classical
  apply with_generic hir
  intro K _ _ _ q hq
  let f : Fin d ↪ Coord n := s.trans (Function.Embedding.inr ..)
  have ind := ind_coords hq (s := f) (show Dominant W (fun p j => coords p (f j)) from dom)
  let r (m : ℕ) (j : Fin d) := (Real.exp ((m:ℝ)*v j) : ℂ)
  have hn (m j) : r m j ≠ 0 := by simp [r]
  obtain ⟨z,hz⟩ := signal_scaling hc hq (fun j => raw (f j)) ind r hn
  choose p hp hcalc using hz
  refine ⟨fun j => Real.log ‖z j‖,p,hp,fun m j => ?_⟩
  have h0 : (p m).2 (s j) = z j * r m j := hcalc m j
  have hz' : z j ≠ 0 := left_ne_zero_of_mul (h0 ▸ hc.1 _ (hp _) _)
  change Real.log ‖(p m).2 (s j)‖ = _
  rw [h0,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hz') (norm_ne_zero_iff.mpr (hn m j))]
  rw [show ‖r m j‖ = Real.exp ((m:ℝ)*v j) by exact (Complex.norm_of_nonneg (Real.exp_pos _).le),Real.log_exp]

end EAC.ResultI.StrictCone
end
