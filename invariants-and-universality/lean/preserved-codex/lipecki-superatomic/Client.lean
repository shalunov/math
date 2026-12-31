import Lipecki2018.Answer
open Lipecki2018 Set MeasureTheory
#check countable_points
#print axioms countable_points
#check local_base
#print axioms local_base
#check row_charge
#print axioms row_charge
#check control_rows
#print axioms control_rows
#check good_ideal
#print axioms good_ideal
#check approximate_slice
#print axioms approximate_slice
#check control_all
#print axioms control_all
#check simultaneous_ac
#print axioms simultaneous_ac
#check overlap_charge
#print axioms overlap_charge
#check overlap_zero
#print axioms overlap_zero
#check ac_in_band
#print axioms ac_in_band
#check common_controller
#print axioms common_controller
#check after_theorem_4
#print axioms after_theorem_4
#print IdealOn
#print QuotientAtom
#print Superatomic
#print Charge
#print Extends
#print AC
#print Orthogonal
#print InBand
#print BandDominated

-- Ask only for the original data, and expand the target through the double orthogonal.
example {Ω : Type*} (M N : Set (Set Ω)) (m : IsSetAlgebra M) (n : IsSetAlgebra N)
    (hc : N.Countable) (s : Superatomic N) (μ : Set Ω → ℝ) (h : Charge M μ) :
    let R := generateSetAlgebra (M ∪ N)
    ∃ τ, Charge R τ ∧ ∀ ν, Charge R ν → (∀ A ∈ M, ν A = μ A) →
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ A ∈ R, τ A < δ → ν A < ε) ∧
      (∀ ψ, Charge R ψ → Orthogonal R τ ψ → Orthogonal R ν ψ) := by
  obtain ⟨τ,t,c⟩ := common_controller m n rfl hc s h
  exact ⟨τ,t,fun ν v e => c ν ⟨v,e⟩⟩
