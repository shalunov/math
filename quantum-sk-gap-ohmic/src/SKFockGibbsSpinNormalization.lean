module

public import SKFockGroundMixtureLaw
public import SKFockSpinWard

@[expose] public section

namespace SKFock

open MeasureTheory Set
open scoped ENNReal BigOperators

variable {I L : Type*} [Fintype L] [DecidableEq L]

theorem original_fock_groundMixture_spin_probability (Ω : L → ℝ) (hΩ : ∀ j, 0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i₀ : I) :
    IsProbabilityMeasure (actualGroundSpinMeasure E i₀ (fockEntry Ω hΩ b u none)) := by
  let a := fockEntry Ω hΩ b u none
  let ν := actualGroundSpinMeasure E i₀ a
  have : Countable I := occupation_hilbert_basis_countable b
  have hG := original_gibbs_summable Ω hΩ Γ g b E (fun i => ⟨u i,hu i,he i⟩) 1 zero_lt_one
  have hG' : Summable (fun i => Real.exp (-E i)) := by simpa only [neg_one_mul] using hG
  have := groundLabels_finite E i₀ hG'
  let := Fintype.ofFinite (GroundLabels E i₀)
  have hRow (i : I) : Summable (fun j => (a i j)^2) := (fockEntry_l2 Ω hΩ b u none i).1
  have := actualGroundSpinMeasure_finite E i₀ a hRow
  have hUnity (i : I) : (∑' j,(a i j)^2) = 1 := by
    rw [(fockEntry_l2 Ω hΩ b u none i).2]
    change ‖spinZ (u i : Fock L)‖^2=1
    calc
      _ = ‖(u i : Fock L)‖^2 := by
        simp only [norm_sq_occupation,spinZ_at,mul_pow,spinSign_sq,one_mul]
      _ = _ := by rw [hu i,b.orthonormal.1 i,one_pow]
  have hT := actualGroundSpinMeasure_apply_test E i₀ a hRow (fun _ => (1:ℝ)) 1
    (fun _ => by simp)
  have hN : (∑' i : GroundLabels E i₀,(1:ℝ)) = groundMultiplicity E i₀ := by
    rw [groundMultiplicity,tsum_fintype,Nat.card_eq_fintype_card]
    simp
  simp only [mul_one,hUnity] at hT
  rw [hN,div_self (groundMultiplicity_pos E i₀).ne'] at hT
  change (∫ _ : ℝ,(1:ℝ) ∂ν)=1 at hT
  have hM : ν.real univ=1 := by simpa using hT
  constructor
  change ν univ=1
  have heq := congrArg ENNReal.ofReal hM
  change ENNReal.ofReal (ν univ).toReal=ENNReal.ofReal 1 at heq
  rwa [ENNReal.ofReal_toReal (measure_ne_top ν univ),ENNReal.ofReal_one] at heq

end SKFock

#print axioms SKFock.original_fock_groundMixture_spin_probability
