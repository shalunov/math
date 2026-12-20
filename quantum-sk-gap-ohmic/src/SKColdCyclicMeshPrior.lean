module
public import SKColdFreeMeshPhysicalLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold

def closingMask {n : ℕ} (a : Spins n) : ℝ := if a 0=a (Fin.last n) then 1 else 0

def closedMeshGibbsWeight {n : ℕ} (Γ δ : ℝ) (G : Spins n → ℝ) (a : Spins n) : ℝ :=
  freeP (rho Γ δ) a * (closingMask a * Real.exp (G a))

/-- Exact cyclic prior restriction on every regular physical mesh. The bath
action can ignore the duplicate terminal mark, so no extra site or
coupling is introduced by this representation. -/
theorem cyclic_mesh_exact_prior {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ δ : ℝ} {n : ℕ} {x : Fin (n+1) → ℝ} (prior : RateP Γ μ)
    (hδ : 0<δ) (hx : regular δ x) (G f : Spins n → ℝ) :
    ratioP μ (fun y => closingMask (sampleP x y)*Real.exp (G (sampleP x y)))
      (fun y => f (sampleP x y)) =
        (∑ a : Spins n, closedMeshGibbsWeight Γ δ G a * f a) /
        (∑ a : Spins n, closedMeshGibbsWeight Γ δ G a) := by
  have hprior := priorTest prior hδ hx
  unfold ratioP
  rw [hprior (fun a => (closingMask a*Real.exp (G a))*f a),
    hprior (fun a => closingMask a*Real.exp (G a)),
    mul_div_mul_left _ _ (by norm_num : (1:ℝ)/2≠0)]
  simp only [closedMeshGibbsWeight,mul_assoc]

/-- The closing event identifies the terminal grid value with its existing
first value. This is a bijection with n genuine cyclic sites, not n+1. -/
def closedSpins (n : ℕ) := {a : Spins n // a 0=a (Fin.last n)}

def closeSpinsEquiv {n : ℕ} (h : 0<n) : (Fin n → Bool) ≃ closedSpins n := by
  let zero : Fin n := ⟨0,h⟩
  have h0 : (zero.castSucc : Fin (n+1))=0 := rfl
  let encode (a : Fin n → Bool) : closedSpins n :=
    ⟨Fin.lastCases (a zero) a,by
      rw [←h0]
      simp only [Fin.lastCases_castSucc,Fin.lastCases_last]⟩
  let back (a : closedSpins n) : Fin n → Bool := fun i => a.val i.castSucc
  refine ⟨encode,back,?_,?_⟩
  · intro a
    funext i
    change Fin.lastCases (a zero) a i.castSucc = a i
    exact Fin.lastCases_castSucc i
  · intro a
    apply Subtype.ext
    funext i
    cases i using Fin.lastCases with
    | last =>
      change Fin.lastCases (back a zero) (back a) (Fin.last n) = a.val (Fin.last n)
      rw [Fin.lastCases_last]
      change a.val zero.castSucc = a.val (Fin.last n)
      rw [h0]
      exact a.property
    | cast i =>
      change Fin.lastCases (back a zero) (back a) i.castSucc = back a i
      exact Fin.lastCases_castSucc i

end SKCold
end

#print axioms SKCold.cyclic_mesh_exact_prior
#print axioms SKCold.closeSpinsEquiv
