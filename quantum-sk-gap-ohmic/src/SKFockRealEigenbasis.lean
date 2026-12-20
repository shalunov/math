module

public import SKFockCompactCoupled

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Real ON Hilbert basis and domain-correct eigenvalue equations for every vector. -/
theorem CompactRealResolvent.exists_hilbert_basis_original {A : E →ₗ.[ℝ] E}
    (S : CompactRealResolvent A) (hA : A.IsFormalAdjoint A) :
    ∃ (I : Type) (b : HilbertBasis I ℝ E) (l : I → ℝ),
      ∀ i, ∃ u : A.domain, (u : E) = b i ∧ A u = l i • b i := by
  classical
  let J := {μ : ℝ // μ ≠ 0}
  let V (j : J) := Module.End.eigenspace S.inverse.toLinearMap (j : ℝ)
  let inst (j : J) : FiniteDimensional ℝ (V j) :=
    ContinuousLinearMap.finite_dimensional_eigenspace S.compact j j.property
  let ι (j : J) := Fin (Module.finrank ℝ (V j))
  let b (j : J) : OrthonormalBasis (ι j) ℝ (V j) :=
    letI := inst j
    stdOrthonormalBasis ℝ (V j)
  let f (i : Σ j, ι j) : E := (b i.1 i.2 : V i.1)
  have hv : OrthogonalFamily ℝ (fun j : J => V j) (fun j => (V j).subtypeₗᵢ) :=
    (S.symmetric hA).orthogonalFamily_eigenspaces.comp Subtype.val_injective
  have hon : Orthonormal ℝ f := hv.orthonormal_sigma_orthonormal (fun j => (b j).orthonormal)
  have hspan (j : J) : V j ≤ span ℝ (Set.range f) := by
    intro x hx
    let y : V j := ⟨x, hx⟩
    have h : span ℝ (Set.range ((b j) : ι j → V j)) ≤
        (span ℝ (Set.range f)).comap (V j).subtype := by
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact subset_span ⟨⟨j, i⟩, rfl⟩
    change y ∈ (span ℝ (Set.range f)).comap (V j).subtype
    apply h
    rw [show span ℝ (Set.range ((b j) : ι j → V j)) = ⊤ from (b j).toBasis.span_eq]
    exact mem_top
  have hor : (span ℝ (Set.range f))ᗮ = ⊥ :=
    le_antisymm ((Submodule.orthogonal_le (iSup_le hspan)).trans_eq
      (S.complete_nonzero_modes hA)) bot_le
  let B := HilbertBasis.mkOfOrthogonalEqBot hon hor
  have hB : (B : (Σ j, ι j) → E) = f := HilbertBasis.coe_mkOfOrthogonalEqBot hon hor
  refine ⟨(Σ j, ι j), B, (fun i => (i.1 : ℝ)⁻¹ - S.R), ?_⟩
  intro i
  rw [show B i = f i from congrFun hB i]
  exact S.original_mode i.1 i.1.property (f i)
    (Module.End.mem_eigenspace_iff.mp (b i.1 i.2).property)

variable {L : Type*} [Fintype L]

theorem occupation_hilbert_basis_countable {I : Type*} (b : HilbertBasis I ℝ (Fock L)) :
    Countable I := by
  classical
  have hc (q : Index L) : (Function.support (fun i => (b i) q)).Countable := by
    let u : Fock L := lp.single 2 q 1
    have hs := (square_summable_iff (b.repr u)).2 (lp.memℓp (b.repr u))
    have hh := hs.countable_support
    convert hh using 1
    ext i
    change ((b i) q ≠ 0) ↔ (b.repr u i)^2 ≠ 0
    rw [b.repr_apply_apply, show inner ℝ (b i) u = (b i) q by
      simp [u, lp.inner_single_right]]
    simp
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion hc).mono
  intro i _
  have h : ∃ q, (b i) q ≠ 0 := by
    by_contra! h
    have hz : b i = 0 := lp.ext (funext h)
    simpa [hz] using b.orthonormal.1 i
  obtain ⟨q, hq⟩ := h
  exact Set.mem_iUnion.2 ⟨q, hq⟩

variable [DecidableEq L]

theorem original_countable_real_eigenbasis (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (Γ : ℝ) (g : L → ℝ) :
    ∃ (I : Type) (_ : Countable I) (b : HilbertBasis I ℝ (Fock L)) (l : I → ℝ),
      ∀ i, ∃ u : (coupled Ω hΩ Γ g).domain, (u : Fock L) = b i ∧
        coupled Ω hΩ Γ g u = l i • b i := by
  obtain ⟨S⟩ := original_compact_resolvent Ω hΩ Γ g
  obtain ⟨I, b, l, h⟩ := S.exists_hilbert_basis_original (coupled_symmetric Ω hΩ Γ g)
  exact ⟨I, occupation_hilbert_basis_countable b, b, l, h⟩

end SKFock

#print axioms SKFock.CompactRealResolvent.exists_hilbert_basis_original
#print axioms SKFock.occupation_hilbert_basis_countable
#print axioms SKFock.original_countable_real_eigenbasis
