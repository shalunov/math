module

public import SKFockGibbsColdLimit
public import SKFockActualStatic

@[expose] public section

namespace SKFock

open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal

variable {I L : Type*} [Fintype L] [DecidableEq L]

abbrev GroundMixtureIndex (E : I → ℝ) (i₀ : I) :=
  GroundLabels E i₀ × InelasticIndex E i₀

noncomputable def mixtureFreq (E : I → ℝ) (i₀ : I) (p : GroundMixtureIndex E i₀) : ℝ :=
  E p.2-E i₀

noncomputable def mixtureScale (E : I → ℝ) (i₀ : I) : ℝ :=
  (Real.sqrt (groundMultiplicity E i₀))⁻¹

noncomputable def mixtureAmp (E : I → ℝ) (i₀ : I) (a : Option L → I → I → ℝ)
    (r : Option L) (p : GroundMixtureIndex E i₀) : ℝ :=
  mixtureScale E i₀ * a r p.1 p.2

theorem mixtureScale_sq (E : I → ℝ) (i₀ : I) [Finite (GroundLabels E i₀)] :
    (mixtureScale E i₀)^2 = (groundMultiplicity E i₀)⁻¹ := by
  rw [mixtureScale,inv_pow,Real.sq_sqrt (groundMultiplicity_pos E i₀).le]

omit [Fintype L] [DecidableEq L] in
theorem groundMixture_entrySummable (E : I → ℝ) (i₀ : I)
    (a : Option L → I → I → ℝ) [Finite (GroundLabels E i₀)] (r s : Option L)
    (hr : ∀ j : GroundLabels E i₀,
      Summable (fun i : InelasticIndex E i₀ => (E i-E i₀)*|a r j i*a s j i|)) :
    Summable (fun p : GroundMixtureIndex E i₀ =>
      mixtureFreq E i₀ p*|mixtureAmp E i₀ a r p*mixtureAmp E i₀ a s p|) := by
  have h₀ (p : GroundMixtureIndex E i₀) : 0≤mixtureFreq E i₀ p :=
    sub_nonneg.mpr p.2.property.le
  apply (summable_prod_of_nonneg (fun p => mul_nonneg (h₀ p) (abs_nonneg _))).mpr
  refine ⟨fun j => ?_,summable_of_hasFiniteSupport (Set.toFinite _)⟩
  refine ((hr j).mul_left ((mixtureScale E i₀)^2)).congr fun i => ?_
  unfold mixtureFreq mixtureAmp
  rw [show mixtureScale E i₀*a r j i*(mixtureScale E i₀*a s j i) =
    (mixtureScale E i₀)^2*(a r j i*a s j i) by ring, abs_mul ((mixtureScale E i₀)^2) (a r j i*a s j i),
    abs_of_nonneg (sq_nonneg (mixtureScale E i₀))]
  ring

omit [Fintype L] [DecidableEq L] in
theorem mixtureAxes_eq_ground_average (E : I → ℝ) (i₀ : I)
    (a : Option L → I → I → ℝ) [Finite (GroundLabels E i₀)] (r s : Option L)
    (hm : Summable (fun p : GroundMixtureIndex E i₀ =>
      mixtureFreq E i₀ p*|mixtureAmp E i₀ a r p*mixtureAmp E i₀ a s p|))
    (x : ℝ) (hx : 0<x) :
    axisCross (mixtureFreq E i₀) (mixtureAmp E i₀ a r) (mixtureAmp E i₀ a s) x =
      (groundMultiplicity E i₀)⁻¹ * ∑' j : GroundLabels E i₀,
        axisCross (fun i : InelasticIndex E i₀ => E i-E i₀)
          (fun i => a r j i) (fun i => a s j i) x := by
  have hz (p : GroundMixtureIndex E i₀) : 0≤mixtureFreq E i₀ p :=
    sub_nonneg.mpr p.2.property.le
  have hs := axisCross_summable (mixtureFreq E i₀)
    (mixtureAmp E i₀ a r) (mixtureAmp E i₀ a s) hz hm x hx
  unfold axisCross
  rw [hs.tsum_prod,← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  unfold mixtureFreq mixtureAmp
  rw [show 2*(E i-E i₀)*(mixtureScale E i₀*a r j i)*(mixtureScale E i₀*a s j i) =
    (mixtureScale E i₀)^2*(2*(E i-E i₀)*a r j i*a s j i) by ring,
    mixtureScale_sq,mul_div_assoc]

theorem original_mixture_all_entries_summable (Ω : L → ℝ) (hΩ : ∀ j, 0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i₀ : I) (hmin : ∀ j, E i₀≤E j)
    (r s : Option L) :
    let w := mixtureFreq E i₀
    let A := mixtureAmp E i₀ (fockEntry Ω hΩ b u)
    Summable (fun p => w p*|A r p*A s p|) := by
  have h := original_gibbs_summable Ω hΩ Γ g b E (fun i => ⟨u i,hu i,he i⟩) 1 zero_lt_one
  have hs : Summable (fun i => Real.exp (-E i)) := by simpa only [neg_one_mul] using h
  have := groundLabels_finite E i₀ hs
  apply groundMixture_entrySummable E i₀ (fockEntry Ω hΩ b u) r s
  intro j
  have hj (i : I) : E j≤E i := j.property.symm ▸ hmin i
  have h0 := original_observed_weighted_entry_abs Ω hΩ Γ g b E u hu he j hj r s
  refine (h0.comp_injective (Subtype.val_injective (p := fun i => E i₀<E i))).congr fun i => ?_
  change (E i-E j)*|fockEntry Ω hΩ b u r j i*fockEntry Ω hΩ b u s j i| = _
  rw [j.property]

/-- Correct row for the actual finite ground mixture. The same bare loading
and the **same single δ**, not mδ, survive averaging the squared amplitudes. -/
theorem original_mixture_axis_force_row (Ω : L → ℝ) (hΩ : ∀ j, 0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i₀ : I) (hmin : ∀ j, E i₀≤E j)
    (r : Option L) (k : L) (x : ℝ) (hx : 0<x) :
    let w := mixtureFreq E i₀
    let A := mixtureAmp E i₀ (fockEntry Ω hΩ b u)
    let c := -Real.sqrt (2*Ω k)*g k
    (Ω k^2+x)*axisCross w (A (some k)) (A r) x =
      c*axisCross w (A none) (A r) x + (if r=some k then 1 else 0) := by
  classical
  dsimp only
  have h := original_gibbs_summable Ω hΩ Γ g b E (fun i => ⟨u i,hu i,he i⟩) 1 zero_lt_one
  have hs : Summable (fun i => Real.exp (-E i)) := by simpa only [neg_one_mul] using h
  have := groundLabels_finite E i₀ hs
  let := Fintype.ofFinite (GroundLabels E i₀)
  let a := fockEntry Ω hΩ b u
  let C (q : Option L) (j : GroundLabels E i₀) :=
    axisCross (fun i : InelasticIndex E i₀ => E i-E i₀) (fun i => a q j i) (fun i => a r j i) x
  let c := -Real.sqrt (2*Ω k)*g k
  let d : ℝ := if r=some k then 1 else 0
  let m := groundMultiplicity E i₀
  have hm : 0<m := groundMultiplicity_pos E i₀
  have hrow (j : GroundLabels E i₀) : (Ω k^2+x)*C (some k) j = c*C none j+d := by
    have hj (i : I) : E j≤E i := j.property.symm ▸ hmin i
    have hJ := original_axis_force_row Ω hΩ Γ g b E u hu he j hj r k x hx
    dsimp only at hJ
    simp only [j.property] at hJ
    simpa only [C,c,d,axisCross_restrict_inelastic E i₀ hmin] using hJ
  have heq (q : Option L) := mixtureAxes_eq_ground_average E i₀ a q r
    (original_mixture_all_entries_summable Ω hΩ Γ g b E u hu he i₀ hmin q r) x hx
  rw [heq (some k), heq none]
  change (Ω k^2+x)*(m⁻¹*∑' j,C (some k) j) = c*(m⁻¹*∑' j,C none j)+d
  have hc : ((Fintype.card (GroundLabels E i₀) : ℕ) : ℝ) = m := by
    unfold m groundMultiplicity
    rw [Nat.card_eq_fintype_card]
  simp only [tsum_fintype]
  calc
    _ = m⁻¹ * ∑ j, (Ω k^2+x)*C (some k) j := by rw [← Finset.mul_sum]; ring
    _ = m⁻¹ * ∑ j, (c*C none j+d) := by simp_rw [hrow]
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc]
      field_simp [hm.ne']

end SKFock

#print axioms SKFock.original_mixture_all_entries_summable
#print axioms SKFock.original_mixture_axis_force_row
