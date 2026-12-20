module
public import SKColdPhysicalLineExteriorJoin
public import SKColdArrayGibbsSamples

@[expose] public section
noncomputable section
open Finset MeasureTheory Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold.Current

def centeredOpenSite {n : ℕ} (h : ℝ) (a : Fin (n+1)) (i : Fin (n+1)) : ℝ :=
  h*((i.val:ℝ)-a.val)

def croppedOrderedArray {n : ℕ} (h : ℝ) (K : ℝ→ℝ)
    (a : Fin (n+1)) (R : ℝ) (i j : Fin (n+1)) : ℝ :=
  if R < |centeredOpenSite h a i| ∨ R < |centeredOpenSite h a j| then 0 else
    h^2/2*K (h*(i.val:ℝ)-h*(j.val:ℝ))

theorem centeredOpenSite_regular {n : ℕ} (h : ℝ) (a : Fin (n+1)) :
    regular h (centeredOpenSite h a) := by
  intro i j
  unfold centeredOpenSite
  ring

/-- The finite crop retains all free Markov links and has exactly the
literal retarded clipped path tilt of the original common free prior. -/
theorem open_exterior_crop_via_original_prior
    {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ h : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hh : 0<h)
    {K : ℝ→ℝ} {n : ℕ} (a b : Fin (n+1)) (R : ℝ) :
    openExteriorPair Γ h K a b R =
      ratioP μ (fun y=>Real.exp (boolArrayAction (croppedOrderedArray h K a R)
        (sampleP (centeredOpenSite h a) y)))
      (fun y=>signP y 0*signP y (centeredOpenSite h a b)) := by
  have h0 : centeredOpenSite h a a=0 := by simp [centeredOpenSite]
  rw [←h0]
  change _ = ratioP μ _ (fun y=>boolPair a b (sampleP (centeredOpenSite h a) y))
  rw [original_open_array_samples prior hΓ hh (centeredOpenSite_regular h a)]
  unfold openExteriorPair
  congr 2
  funext e
  cases e with
  | inl e => rfl
  | inr ij => rfl

end SKCold.Current
end

#print axioms SKCold.Current.open_exterior_crop_via_original_prior
