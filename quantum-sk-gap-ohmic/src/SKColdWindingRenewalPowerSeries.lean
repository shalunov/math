module
public import SKColdWindingRenewalAlgebra

@[expose] public section
noncomputable section
open Finset
open scoped ENNReal Classical BigOperators
namespace SKCold.Winding

def seriesRenewal (F P : ℤ → ℝ≥0∞) (τ : ℝ≥0∞) (z : ℤ) : ℝ≥0∞ :=
  ∑' n : ℕ, τ^n*convolutionSteps F P n z

private theorem conv_tsum_left {I : Type} (F : I → ℤ → ℝ≥0∞) (K : ℤ → ℝ≥0∞) (z : ℤ) :
    latticeConv (fun x => ∑' i,F i x) K z=∑' i,latticeConv (F i) K z := by
  simp only [latticeConv,←ENNReal.tsum_mul_right]
  exact ENNReal.tsum_comm

private theorem conv_tsum_right {I : Type} (F : ℤ → ℝ≥0∞) (K : I → ℤ → ℝ≥0∞) (z : ℤ) :
    latticeConv F (fun x => ∑' i,K i x) z=∑' i,latticeConv F (K i) z := by
  simp only [latticeConv,←ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm

private theorem conv_smul_left (F K : ℤ → ℝ≥0∞) (c : ℝ≥0∞) :
    latticeConv (fun x => c*F x) K=(fun x => c*latticeConv F K x) := by
  funext z
  simp only [latticeConv,mul_assoc,ENNReal.tsum_mul_left]

private theorem conv_smul_right (F K : ℤ → ℝ≥0∞) (c : ℝ≥0∞) :
    latticeConv F (fun x => c*K x)=(fun x => c*latticeConv F K x) := by
  funext z
  unfold latticeConv
  rw [←ENNReal.tsum_mul_left]
  exact tsum_congr fun _ => by dsimp only; ac_rfl

private def natPairLevel : (ℕ×ℕ) ≃ (Σ n : ℕ, Fin (n+1)) :=
  { toFun := fun p => ⟨p.1+p.2,⟨p.1,by omega⟩⟩
    invFun := fun s => (s.2.val,s.1-s.2.val)
    left_inv := fun p => Prod.ext rfl (by change p.1+p.2-p.1=p.2; omega)
    right_inv := by
      rintro ⟨n,i⟩
      have hi : i.val≤n := Nat.le_of_lt_succ i.isLt
      have hn : i.val+(n-i.val)=n := Nat.add_sub_of_le hi
      apply Sigma.ext hn
      apply (Fin.heq_ext_iff (congrArg (fun k : ℕ => k+1) hn)).mpr
      rfl }

private theorem grouped_nat_pairs (u : ℕ → ℝ≥0∞) :
    (∑' m : ℕ,∑' n : ℕ,u (m+n))=∑' k : ℕ,((k:ℝ≥0∞)+1)*u k := by
  calc
    _ = ∑' p : ℕ×ℕ,u (p.1+p.2) := (ENNReal.tsum_prod (f := fun m n => u (m+n))).symm
    _ = ∑' s : Σ k : ℕ, Fin (k+1),u s.1 := natPairLevel.tsum_eq (fun s => u s.1)
    _ = _ := by
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro k
      rw [tsum_fintype]
      change (∑ _j : Fin (k+1),u k)=_
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]

/-- Exact nonnegative power-series identity for the source Picard derivative.
The sums are not bounded by hand or truncated, even if a raw ENNReal
input is infinite. For τ≤1 under the physical margin both sides are finite;
the real derivative and source domination are separate links. -/
theorem renewal_riccati_series (F K : ℤ → ℝ≥0∞) (τ : ℝ≥0∞) (z : ℤ) :
    let P := latticeConv K F
    latticeConv (latticeConv (seriesRenewal F P τ) K) (seriesRenewal F P τ) z =
      ∑' n : ℕ,((n:ℝ≥0∞)+1)*τ^n*convolutionSteps F P (n+1) z := by
  let P := latticeConv K F
  let W (n : ℕ) (x : ℤ) := τ^n*convolutionSteps F P n x
  have hW : seriesRenewal F P τ = fun x => ∑' n : ℕ,W n x := rfl
  change latticeConv (latticeConv (seriesRenewal F P τ) K) (seriesRenewal F P τ) z=_
  rw [hW]
  have hLeft : latticeConv (fun x => ∑' n : ℕ,W n x) K =
      fun x => ∑' n : ℕ,latticeConv (W n) K x :=
    funext (conv_tsum_left W K)
  rw [hLeft,conv_tsum_left]
  simp_rw [conv_tsum_right]
  calc
    _ = ∑' m : ℕ,∑' n : ℕ, τ^(m+n)*convolutionSteps F P (m+n+1) z := by
      apply tsum_congr
      intro m
      apply tsum_congr
      intro n
      dsimp only [W]
      rw [conv_smul_left,conv_smul_right,conv_smul_left,renewal_coefficient_fusion,pow_add]
      dsimp only [P]
      ac_rfl
    _ = _ := by
      simpa only [mul_assoc] using grouped_nat_pairs
        (fun n => τ^n*convolutionSteps F P (n+1) z)

end SKCold.Winding
end
#print axioms SKCold.Winding.renewal_riccati_series
