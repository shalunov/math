module

public import SKStrongDysonBounds

@[expose] public section


noncomputable section
namespace SK.PhysicalRenewal.Mehl
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fixed exterior spin tags do not alter either Dyson expansion.
They enter as one initial bounded map P and one intermediate bounded map Q.
The coefficient/occupation absolute sum is supplied by an independent
per-label domination, not assumed without being recorded. -/
theorem r102_tagged_two_dyson_row_sum
    (D₀ D₁ : ℝ → E →L[ℝ] E) (B U₀ U₁ P Q : E →L[ℝ] E)
    (s t : ℝ) (x : E) (L : E →L[ℝ] ℝ) (w : ℕ × ℕ → ℝ)
    (sw : Summable w)
    (hw : ∀ k l,w (k,l) = L (dysonWord D₁ B (Q (dysonWord D₀ B (P x) k s)) l t))
    (h₀ : HasSum (fun k=>dysonWord D₀ B (P x) k s) (U₀ (P x)))
    (h₁ : ∀ y,HasSum (fun l=>dysonWord D₁ B y l t) (U₁ y)) :
    (∑' p,w p) = L (U₁ (Q (U₀ (P x)))) := by
  rw [sw.tsum_prod]
  calc
    _ = ∑' k,L (U₁ (Q (dysonWord D₀ B (P x) k s))) := by
      apply tsum_congr
      intro k
      simp_rw [hw]
      exact (L.hasSum (h₁ _)).tsum_eq
    _ = _ := ((L.comp (U₁.comp Q)).hasSum h₀).tsum_eq

end SK.PhysicalRenewal.Mehl
#print axioms SK.PhysicalRenewal.Mehl.r102_tagged_two_dyson_row_sum
