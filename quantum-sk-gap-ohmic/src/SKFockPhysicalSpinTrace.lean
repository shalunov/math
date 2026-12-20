module

public import SKRealSpectralStrong
public import SKFockGibbsSpinWeak

@[expose] public section


noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace SKFock

variable {I L : Type*} [Fintype L] [DecidableEq L]

/-- Positive normalized spectral lag of the literal finite oscillator spin.
This is an equation with the actual Gibbs partition, also at both endpoints. -/
theorem actualThermalSpin_fold_eq_trueGibbs (Ω : L → ℝ) (hΩ : ∀ j, 0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i)
    {β t : ℝ} (hβ : 0<β) (ht : 0≤t) (hbt : t≤β) :
    let a := fockEntry Ω hΩ b u none
    (∫ w, SKJointKMS.fold β t w ∂actualThermalSpinMeasure β E a) =
      trueGibbsLag E (fun i j => (a i j)^2) β t := by
  dsimp only
  let a := fockEntry Ω hΩ b u none
  let m := actualThermalSpinWeight β E a
  have : Countable I := occupation_hilbert_basis_countable b
  have hZ := fockPartition_pos Ω hΩ Γ g b E u hu he β hβ
  have hs := exact_fock_entry_edge_moment Ω hΩ Γ g b E u hu he β hβ none
  have hms : Summable m := hs.div_const _
  have hm0 (p : I×I) : 0≤m p :=
    div_nonneg (mul_nonneg (SKJointKMS.edge_nonneg ..) (sq_nonneg _)) hZ.le
  have hm : Summable (fun p => m p * ‖SKJointKMS.fold β t (SKJointKMS.frequency E p)‖) := by
    refine hms.of_nonneg_of_le (fun p => mul_nonneg (hm0 p) (norm_nonneg _)) ?_
    intro p
    rw [Real.norm_of_nonneg (SKJointKMS.fold_nonneg ..)]
    exact mul_le_of_le_one_right (hm0 p) (SKJointKMS.fold_le_one ht hbt (abs_nonneg _))
  have href := SKJointKMS.raw_tsum_fold ht hbt E (fun i j => (a i j)^2)
    (fun i j => congrArg (fun z : ℝ => z^2) (fockEntry_symm Ω hΩ b u hu none i j))
    (hs.congr (fun p => by rw [abs_of_nonneg (sq_nonneg (a p.1 p.2))]))
  unfold actualThermalSpinMeasure trueGibbsLag
  rw [SKJointKMS.atoms_integral _ _ hm0 hm, href, ← tsum_div_const]
  apply tsum_congr
  intro p
  unfold m actualThermalSpinWeight SKJointKMS.edgeMass
  ring

/-- Literal original heat–spin–heat–spin insertion, in exactly the energy
basis and unnormalized heat orbit of the original finite-mode path theorem.
Absolute summability follows from the true Gibbs edge weights, not from
finite-rank truncation. No path-law identity is claimed here. -/
theorem original_fock_spin_insertions_trace (Ω : L → ℝ) (hΩ : ∀ j, 0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i)
    {C : ℝ} (floor : ∀ i, -C≤E i)
    {β t : ℝ} (hβ : 0<β) (ht : 0≤t) (hbt : t≤β) :
    let V := SK.PhysicalRenewal.Mehl.spectralOrbit b E floor
    let d (i : I) := ⟪b i,V (β-t) (spinZ (V t (spinZ (b i))))⟫_ℝ
    Summable (fun i => |d i|) ∧
      (∑' i, d i) / fockPartition β E =
      trueGibbsLag E (fun i j => (fockEntry Ω hΩ b u none i j)^2) β t := by
  intro V d
  let a := fockEntry Ω hΩ b u none
  let r := SKJointKMS.raw β t E (fun i j => (a i j)^2)
  have hraw : Summable r := SKJointKMS.raw_summable ht hbt E _
    ((exact_fock_entry_edge_moment Ω hΩ Γ g b E u hu he β hβ none).congr
      (fun p => by rw [abs_of_nonneg (sq_nonneg (a p.1 p.2))]))
  have hf (s : ℝ) (hs : 0≤s) (x : Fock L) (i : I) :
      ⟪b i,V s x⟫_ℝ=Real.exp (-s*E i)*⟪b i,x⟫_ℝ := by
    simp only [← b.repr_apply_apply, V, SK.PhysicalRenewal.Mehl.spectralOrbit_repr, max_eq_left hs]
  have ha (i j : I) : ⟪b j,spinZ (b i)⟫_ℝ = a i j := by
    change _=⟪b j,spinZ (u i : Fock L)⟫_ℝ
    rw [hu i]
  have ha' (i j : I) : ⟪spinZ (b i),b j⟫_ℝ = a i j :=
    (real_inner_comm (b j) (spinZ (b i))).trans (ha i j)
  have hd (i : I) : d i=∑' j, r (i,j) := by
    change ⟪b i,V (β-t) (spinZ (V t (spinZ (b i))))⟫_ℝ=_
    rw [hf _ (sub_nonneg.mpr hbt), ← spinZ_symmetric,
      ← b.tsum_inner_mul_inner (spinZ (b i)) (V t (spinZ (b i))), ← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [hf _ ht]
    simp_rw [ha,ha']
    calc
      _ = (Real.exp (-(β-t)*E i)*Real.exp (-t*E j))*(a i j)^2 := by ring
      _ = r (i,j) := by
        unfold r SKJointKMS.raw SKJointKMS.heat
        rw [← Real.exp_add]
        (congr 2; ring)
  have h0 (i : I) : 0≤d i := by
    rw [hd]; exact tsum_nonneg (fun _ => by unfold r SKJointKMS.raw SKJointKMS.heat; positivity)
  constructor
  · simp_rw [abs_of_nonneg (h0 _)]
    exact hraw.prod.congr (fun i => (hd i).symm)
  · rw [trueGibbsLag, hraw.tsum_prod]
    simp_rw [hd]

/-- Operator-side bounded spin pins identified with the physical positive
folded spin measure, with the actual normalizing trace. -/
theorem original_fock_spin_insertions_fold (Ω : L → ℝ) (hΩ : ∀ j, 0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i)
    {C : ℝ} (floor : ∀ i, -C≤E i)
    {β t : ℝ} (hβ : 0<β) (ht : 0≤t) (hbt : t≤β) :
    let V := SK.PhysicalRenewal.Mehl.spectralOrbit b E floor
    (∑' i, ⟪b i,V (β-t) (spinZ (V t (spinZ (b i))))⟫_ℝ) / fockPartition β E =
      ∫ w, SKJointKMS.fold β t w ∂actualThermalSpinMeasure β E (fockEntry Ω hΩ b u none) := by
  dsimp only
  exact (original_fock_spin_insertions_trace Ω hΩ Γ g b E u hu he floor hβ ht hbt).2.trans
    (actualThermalSpin_fold_eq_trueGibbs Ω hΩ Γ g b E u hu he hβ ht hbt).symm

end SKFock

#print axioms SKFock.actualThermalSpin_fold_eq_trueGibbs
#print axioms SKFock.original_fock_spin_insertions_trace
#print axioms SKFock.original_fock_spin_insertions_fold
