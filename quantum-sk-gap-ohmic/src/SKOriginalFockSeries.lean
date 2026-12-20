module

public import SKOriginalFockDuhamel
public import SKVolterraSeries

@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J] [DecidableEq J]

private theorem spectralOrbit_norm_le {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : HilbertBasis I ℝ E) (ell : I→ℝ) {C t : ℝ} (hC : ∀i,-C≤ell i) :
    ‖spectralOrbit b ell hC t‖≤Real.exp (max t 0*C) := realSpectralHeat_norm_le b ell hC _

private theorem spectralOrbit_local_norm {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : HilbertBasis I ℝ E) (ell : I→ℝ) {C : ℝ} (hC0 : 0≤C) (hC : ∀i,-C≤ell i)
    (t : ℝ) : ∃ A : ℝ, ∀ᶠ s in 𝓝 t, ‖spectralOrbit b ell hC s‖≤A := by
  refine ⟨Real.exp ((max t 0+1)*C),?_⟩
  have h : t < max t 0+1 := by have := le_max_left t (0:ℝ); linarith
  filter_upwards [gt_mem_nhds h] with s hs
  refine (spectralOrbit_norm_le b ell hC).trans (Real.exp_le_exp.mpr ?_)
  have h0 : 0≤max t 0+1 := by have := le_max_right t (0:ℝ); linarith
  exact mul_le_mul_of_nonneg_right (max_le hs.le h0) hC0

/-- The original, genuinely coupled positive-time oscillator/spin heat equals
the convergent ordered transverse-flip series on every original Hamiltonian
domain vector. In particular one may take any finite occupation vector. -/
theorem original_fock_spin_series {I : Type*} {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (b : HilbertBasis I ℝ (SKFock.Fock J)) (ell : I→ℝ)
    (hb : ∀ i, ∃ x : SKFock.bathDomain Ω, (x:SKFock.Fock J)=b i ∧
      SKFock.coupled Ω hΩ Γ g x=ell i • b i)
    {β : ℝ} (hβ : 0≤β) (x : SKFock.bathDomain Ω) :
    let V := spectralOrbit b ell (originalEigenvalue_floor hΩ Γ g b ell hb)
    let U := spectralOrbit (originalDrivenBasis Ω g) (drivenEigenvalue Ω g) (drivenEigenvalue_lower hΩ g)
    V β (x:SKFock.Fock J)=∑' n,dysonWord U (Γ • originalPauliX) (x:SKFock.Fock J) n β := by
  let c₀ := physicalElastic Ω g
  let c := originalEnergyFloor Ω Γ g
  let C := max c₀ c
  let U := spectralOrbit (originalDrivenBasis Ω g) (drivenEigenvalue Ω g) (drivenEigenvalue_lower hΩ g)
  let V := spectralOrbit b ell (originalEigenvalue_floor hΩ Γ g b ell hb)
  have h0 : 0≤c₀ := by
    unfold c₀ physicalElastic
    exact Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hΩ j).le
  have h1 : 0≤c := originalEnergyFloor_nonneg hΩ Γ g
  have hU (t : ℝ) (ht : t∈Icc 0 β) : ‖U t‖≤Real.exp (C*t) := by
    refine (spectralOrbit_norm_le _ _ _).trans (Real.exp_le_exp.mpr ?_)
    rw [max_eq_left ht.1,mul_comm C]
    exact mul_le_mul_of_nonneg_left (le_max_left c₀ c) ht.1
  have hV (t : ℝ) (ht : t∈Icc 0 β) : ‖V t‖≤Real.exp (C*t) := by
    refine (spectralOrbit_norm_le _ _ _).trans (Real.exp_le_exp.mpr ?_)
    rw [max_eq_left ht.1,mul_comm C]
    exact mul_le_mul_of_nonneg_left (le_max_right c₀ c) ht.1
  have h := volterra_series (D:=U) (B:=Γ • originalPauliX) (f:=fun t => U t (x:SKFock.Fock J))
    (v:=fun t => V t (x:SKFock.Fock J)) (R:=‖(x:SKFock.Fock J)‖) hβ
    (fun y => spectralOrbit_continuous _ _ h0 _ y) (spectralOrbit_local_norm _ _ h0 _)
    (spectralOrbit_continuous _ _ h0 _ _) (spectralOrbit_continuous _ _ h1 _ _) hU
    (fun t ht => (U t).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hU t ht) (norm_nonneg _)))
    (fun t ht => (V t).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hV t ht) (norm_nonneg _)))
    (fun t ht => original_fock_transverse_duhamel hΩ Γ g b ell hb ht.1 x)
  simp_rw [volterraIterate_bare] at h
  exact h

#print axioms original_fock_spin_series
end SK.PhysicalRenewal.Mehl
