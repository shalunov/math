import ActivePartitions1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Parts
open IU1795.Ordinary.Size
open IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}}

variable {S₀ F₀ R₀ T₀ π ρ : S.{u}} {D₁ : DomainsOn V O Θ K}

variable {F : Type} [Fintype F] [AddCommGroup F] [DecidableEq F] (L : Rules c W N)
    {x₀ : Site W →₀ F}

def rationalCost {k : ℕ} (p : Fin k → ℕ × ℕ) : ℚ :=
  ∑ i, ((p i).2 : ℚ)^2 / ((p i).1 : ℚ)^2

theorem castCost {k : ℕ} (p : Fin k → ℕ × ℕ) : (rationalCost p : ℝ) = cost p := by
  unfold rationalCost cost
  push_cast
  rfl

theorem attained (prices : Prices V N Q) (h : Transport.Vector V W N F v)
    (read : Reads N v x₀) : ∃ k, ∃ p : Fin k → ℕ × ℕ, sheet N p ∈ V ∧
      Record L v (sheet N p) ∧ (rationalCost p : ℝ) = mass L x₀ ^ (4 : ℕ) ∧
        ∀ j (f : Fin j → ℕ × ℕ), Record L v (sheet N f) → rationalCost f ≤ rationalCost p := by
  obtain ⟨k,p,f,t,e⟩ := peakPlan L x₀
  have u : pairSet (rad N 0 0) (sheet N p) ∈ Q := by
    refine (prices.2 _).mpr ⟨0,0,k,p,?_,.refl _⟩
    rw [e]
    simp only [dyad,Nat.cast_zero,zero_div,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact pow_nonneg (mass_nonneg L x₀) _
  refine ⟨_,p,sndIn c (c.down prices.1 u),writePlan L h read t,(castCost p).trans e,
    fun j g b => ?_⟩
  obtain ⟨l,a⟩ := readPlan L h read b
  obtain ⟨w,v⟩ := priced L a
  apply (Rat.cast_le (K := ℝ)).mp
  rw [castCost,castCost,e,← v,← Real.rpow_natCast,show ((4:ℕ):ℝ) = 4 by norm_num]
  exact IU179.Packing.energy_le _ _ _ _ (by norm_num) _ w.1

end IU1795.Ordinary.Parts
end
