module
public import SKColdCurrentOpenMesh

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace SKCold.Current

def originalMeshPair {n : ℕ} (Γ δ : ℝ) (K : ℝ → ℝ) (x : Fin (n+1) → ℝ)
    (i j : Fin (n+1)) : ℝ :=
  ∑ a : Transfer.Spins n, Transfer.gibbs Γ δ 0 K x a * (Transfer.spin a i * Transfer.spin a j)

theorem originalMeshPair_eq {n : ℕ} {Γ δ : ℝ} (hΓ : 0<Γ) (hδ : 0<δ)
    (K : ℝ → ℝ) (x : Fin (n+1) → ℝ) (i j : Fin (n+1)) :
    originalMeshPair Γ δ K x i j =
      spinExpect (bondAction (meshSrc n) (meshDst n) (openMeshJ Γ δ K x)) (endpointParity i j) := by
  let : DecidableEq (Fin (n+1)) := Classical.decEq _
  let H := bondAction (meshSrc n) (meshDst n) (openMeshJ Γ δ K x)
  let C := (meshScale (Marked.rho Γ δ))^n
  have hc : C≠0 := (pow_ne_zero n (meshScale_pos (Marked.rho_range hΓ hδ).2).ne')
  have hZ : (∑ a : Transfer.Spins n, Transfer.weight Γ δ 0 K x a) = C*spinPartition H 0 := by
    have h0 (σ : Fin (n+1) → Parity) : spinDot σ 0=0 := by simp [spinDot]
    simp only [meshWeight_exact hΓ hδ,spinPartition,h0,spinChar_zero,mul_one,Finset.mul_sum,C,H]
    exact Fintype.sum_equiv (meshEncode n)
      (fun a => C * Real.exp (H (meshEncode n a))) (fun a => C * Real.exp (H a)) (fun _ => rfl)
  have hA : (∑ a : Transfer.Spins n,
      Transfer.weight Γ δ 0 K x a * (Transfer.spin a i * Transfer.spin a j)) =
      C*spinPartition H (endpointParity i j) := by
    simp only [meshWeight_exact hΓ hδ,spinPartition,endpointParity,spinDot_add_right,
      spinDot_site,spinChar_add,Finset.mul_sum,C,H]
    apply Fintype.sum_equiv (meshEncode n)
    intro a
    rw [mesh_sign,mesh_sign,mul_assoc]
  calc
    _ = (∑ a : Transfer.Spins n,
      Transfer.weight Γ δ 0 K x a * (Transfer.spin a i * Transfer.spin a j)) /
        (∑ a : Transfer.Spins n, Transfer.weight Γ δ 0 K x a) := by
      unfold originalMeshPair Transfer.gibbs
      rw [Finset.sum_div]
      simp only [div_mul_eq_mul_div]
      apply Finset.sum_congr (by ext a; simp)
      intro a _
      apply congrArg (fun Z : ℝ => Transfer.weight Γ δ 0 K x a *
        (Transfer.spin a i * Transfer.spin a j) / Z)
      exact Finset.sum_congr (by ext b; simp) (fun _ _ => rfl)
    _ = spinExpect H (endpointParity i j) := by
      rw [hA,hZ,mul_div_mul_left _ _ hc]
      rfl

/-- Zero-field monotonicity in the literal original open telegraph mesh's
retarded bath, including the physical nonnegative min clip. -/
theorem originalMeshPair_monotone_bath {n : ℕ} {Γ δ : ℝ} (hΓ : 0<Γ) (hδ : 0<δ)
    {K L : ℝ → ℝ} (hK : ∀ t,0≤K t) (hle : ∀ t, K t≤L t)
    (x : Fin (n+1) → ℝ) (i j : Fin (n+1)) :
    originalMeshPair Γ δ K x i j ≤ originalMeshPair Γ δ L x i j := by
  rw [originalMeshPair_eq hΓ hδ,originalMeshPair_eq hΓ hδ]
  refine originalSpin_expect_boundary_delete _ _ (openMeshJ_nonneg hΓ hδ hK x) ?_ _
  intro e
  cases e with
  | inl _ => exact le_rfl
  | inr e => exact mul_le_mul_of_nonneg_left (hle _) (by positivity)

end SKCold.Current
end

#print axioms SKCold.Current.originalMeshPair_eq
#print axioms SKCold.Current.originalMeshPair_monotone_bath
