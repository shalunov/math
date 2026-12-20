module

public import SKFockShorted
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

namespace SKFock

open Submodule
open scoped BigOperators

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Compact symmetric Hilbert diagonalization including every zero mode. -/
theorem exists_real_compact_hilbert_basis (K : E →L[ℝ] E) (hK : IsCompactOperator K)
    (hs : K.toLinearMap.IsSymmetric) :
    ∃ (J : Type u) (b : HilbertBasis J ℝ E) (μ : J → ℝ), ∀ j, K (b j) = μ j • b j := by
  classical
  let V (μ : ℝ) := Module.End.eigenspace K.toLinearMap μ
  have hVker (μ : ℝ) : V μ = LinearMap.ker (K - μ • (1 : E →L[ℝ] E)).toLinearMap := by
    ext x
    rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker]
    change K x = μ • x ↔ K x - μ • x = 0
    exact sub_eq_zero.symm
  let inst (μ : ℝ) : CompleteSpace (V μ) := by
    rw [hVker]
    exact (K - μ • (1 : E →L[ℝ] E)).isClosed_ker.completeSpace_coe
  choose ι b hb using fun μ : ℝ =>
    letI := inst μ
    exists_hilbertBasis (𝕜 := ℝ) (E := V μ)
  let f (i : Σ j, ι j) : E := (b i.1 i.2 : V i.1)
  have hv : OrthogonalFamily ℝ (fun μ : ℝ => V μ) (fun μ => (V μ).subtypeₗᵢ) :=
    hs.orthogonalFamily_eigenspaces
  have hon : Orthonormal ℝ f := hv.orthonormal_sigma_orthonormal (fun j => (b j).orthonormal)
  let P := (span ℝ (Set.range f)).topologicalClosure
  have hspan (j : ℝ) : V j ≤ P := by
    intro x hx
    let y : V j := ⟨x, hx⟩
    let U := P.comap (V j).subtype
    have h : span ℝ (Set.range ((b j) : ι j → V j)) ≤ U := by
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact (span ℝ (Set.range f)).le_topologicalClosure (subset_span ⟨⟨j, i⟩, rfl⟩)
    have hclosed : IsClosed (U : Set (V j)) := isClosed_closure.preimage continuous_subtype_val
    have hcl := (span ℝ (Set.range ((b j) : ι j → V j))).topologicalClosure_minimal h hclosed
    rw [(b j).dense_span] at hcl
    exact hcl (show y ∈ (⊤ : Submodule ℝ (V j)) from mem_top)
  have horth : Pᗮ = ⊥ :=
    le_antisymm ((Submodule.orthogonal_le (iSup_le hspan)).trans_eq
      (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hK hs)) bot_le
  have hor : (span ℝ (Set.range f))ᗮ = ⊥ := by
    rw [← Submodule.orthogonal_closure]
    exact horth
  let B := HilbertBasis.mkOfOrthogonalEqBot hon hor
  have hB : (B : (Σ j, ι j) → E) = f := HilbertBasis.coe_mkOfOrthogonalEqBot hon hor
  refine ⟨(Σ j, ι j), B, Sigma.fst, ?_⟩
  intro i
  rw [show B i = f i from congrFun hB i]
  exact Module.End.mem_eigenspace_iff.mp (b i.1 i.2).property

end SKFock

#print axioms SKFock.exists_real_compact_hilbert_basis
