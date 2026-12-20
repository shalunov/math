module

public import SKR102OriginalFiniteScalarSlabWords

@[expose] public section

noncomputable section
open Set Filter Finset MeasureTheory Micro
open scoped ENNReal InnerProductSpace lp BigOperators Classical
namespace SK
open PhysicalRenewal.Mehl
variable {I : Type*} [Fintype I]

set_option maxHeartbeats 2500000 in
/-- The explicit scalar occupation-word sum has exactly the physical
finite marked partition times the one free spin/bath normalizer.
The premise is literal mode realization of the chosen L² mark,
not an operator trace or Fubini identity. -/
theorem r102_original_summed_two_slab_scalar_words {N : ℕ} (hN : 0<N)
    {Γ β τ : ℝ} (hΓ : 0≤Γ) (hτ : 0<τ) (hr : τ<β)
    {Ω : I→ℝ} (hΩ : ∀ l,0<Ω l)
    (U : FiniteBathFock (Fin N×I) ≃ₗᵢ[ℝ] FiniteBathSpatial (Fin N×I))
    (g amp0 amp1 : I→ℝ) {K : Kern} (hK : r102ReplicatedSlabRawMark β τ Ω g amp0 amp1 =ᵐ[clock2] K)
    (G : Sample N) :
    ENNReal.ofReal (r102CommonSlabSpinBathZfree (N:=N) Γ β Ω * volumeZ Γ β 1 0 K G) =
      r102ClosedTwoSlabScalarSum Γ β τ
        (r102ReplicatedOriginalTwoSlabWord hN hτ hr hΩ U g amp0 amp1 G) := by
  have hβ := hτ.trans hr
  let O := originalCommonRingNormalizer (fun j : Fin N×I=>Ω j.2) β
  let P := partition (basis (0 : Cube N→ℝ) Γ) β
  have pO : 0<O := originalCommonRingNormalizer_pos (fun j : Fin N×I=>hΩ j.2) hβ
  have pP : 0<P := partition_pos (basis (0 : Cube N→ℝ) Γ) β
  let F (H : History N) := ENNReal.ofReal (O*pathWeight β 1 0 K G H)
  let W := r102ReplicatedOriginalTwoSlabWord hN hτ hr hΩ U g amp0 amp1 G
  let S := r102ClosedTwoSlabScalarSum Γ β τ W
  have mW : Measurable (pathWeight β 1 0 K G) := by
    unfold pathWeight
    have m₀ : Measurable (fun H : History N=>1*Gaction β G H) :=
      measurable_const.mul (G_meas β G)
    have m₁ : Measurable (fun H : History N=>(N:ℝ)*markTerm β 0 K H) :=
      measurable_const.mul (mark_meas N β 0 K)
    exact (m₀.add m₁).exp
  have mO : Measurable (fun H : History N=>O*pathWeight β 1 0 K G H) :=
    measurable_const.mul mW
  have mF : Measurable F := ENNReal.measurable_ofReal.comp mO
  have intF : (∫⁻ H,F H ∂freeLoops N Γ β)=ENNReal.ofReal (O*volumeZ Γ β 1 0 K G) := by
    unfold F volumeZ
    rw [←integral_const_mul,ofReal_integral_eq_lintegral_ofReal
      ((weight_int hΓ hβ 1 0 K G).const_mul O)]
    exact ae_of_all _ fun H=>mul_nonneg pO.le (Real.exp_pos _).le
  have eqW : ∀ p q x l r, ∀ᵐ c ∂r102TwoSlabAbsoluteMeasure p q β τ,
      F (r102TwoSlabJoinedRecord τ x l r c)=W p q x l r c := by
    intro p q x l r
    filter_upwards [r102_scalar_product_calendar_ae (p:=p) (q:=q) β τ] with c hc
    unfold W r102ReplicatedOriginalTwoSlabWord F
    exact congrArg ENNReal.ofReal
      (r102_original_two_slab_word_weight hN hτ hr hΩ U g amp0 amp1 hK G x l r c hc.1 hc.2).symm
  have sc : ENNReal.ofReal (O*volumeZ Γ β 1 0 K G)=ENNReal.ofReal (P⁻¹)*S :=
    intF.symm.trans (r102_scalar_cut_of_ae hΓ hτ.le hr.le F mF W eqW)
  change ENNReal.ofReal (P*O*volumeZ Γ β 1 0 K G)=S
  rw [mul_assoc,ENNReal.ofReal_mul pP.le,sc,←mul_assoc,←ENNReal.ofReal_mul pP.le,
    mul_inv_cancel₀ pP.ne',ENNReal.ofReal_one,one_mul]

end SK
#print axioms SK.r102_original_summed_two_slab_scalar_words
