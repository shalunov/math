module
public import EACTightTranscendence2A
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Theorem 2A. Relative rational rank modulo the stable span

The rank restriction on the numerical hypothesis concerns a quotient
by a finite rational span. We convert it into tests with integral rows,
including the case of dependent (or empty) initial data.
-/

@[expose] public section
noncomputable section
open Set
namespace EAC.Theorem2A

variable {m n : ℕ}

/-- The finite-rank additive group used in the small-pair selection. -/
abbrev Gamma (a : Vec m) := Submodule.span ℚ (range a)

theorem relRank_quotient (a : Vec m) (x : Vec n) :
    relRank a x = Module.finrank ℚ (Submodule.span ℚ (range ((Gamma a).mkQ ∘ x))) := by
  let A := Gamma a
  let B := Gamma x
  let f := A.mkQ.comp B.subtype
  have : FiniteDimensional ℚ A := FiniteDimensional.span_of_finite ℚ (finite_range a)
  have : FiniteDimensional ℚ B := FiniteDimensional.span_of_finite ℚ (finite_range x)
  have h₁ := A.finrank_sup_add_finrank_inf_eq B
  have h₂ := f.finrank_range_add_finrank_ker
  have hk : Module.finrank ℚ (LinearMap.ker f) = Module.finrank ℚ ↥(A ⊓ B) := by
    rw [← B.finrank_map_subtype_eq, LinearMap.ker_comp, Submodule.ker_mkQ,
      Submodule.map_comap_subtype, inf_comm]
  have hr : LinearMap.range f = Submodule.span ℚ (range (A.mkQ ∘ x)) := by
    rw [LinearMap.range_comp, Submodule.range_subtype, range_comp]
    exact Submodule.map_span _ _
  rw [hk,hr] at h₂
  unfold relRank rQ
  rw [append_range,Submodule.span_union]
  change Module.finrank ℚ ↥(A ⊔ B) - Module.finrank ℚ A = Module.finrank ℚ
    (Submodule.span ℚ (range (A.mkQ ∘ x)))
  omega

theorem relRank_le (a : Vec m) (x : Vec n) : relRank a x ≤ n := by
  rw [relRank_quotient]
  simpa only [Fintype.card_fin,Set.finrank] using finrank_range_le_card (R := ℚ) ((Gamma a).mkQ ∘ x)

theorem relRank_zero (a : Vec m) (x : Vec n) :
    relRank a x = 0 ↔ ∀ i, x i ∈ Gamma a := by
  have := FiniteDimensional.span_of_finite ℚ (finite_range ((Gamma a).mkQ ∘ x))
  rw [relRank_quotient,Submodule.finrank_eq_zero,Submodule.span_eq_bot]
  simp only [forall_mem_range,Function.comp_apply,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]

theorem row_mod_gamma (a : Vec m) (x : Vec n) (l : Row n) :
    ∑ i, l i • ((Gamma a).mkQ ∘ x) i = 0 ↔ lin l x ∈ Gamma a := by
  rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply]
  simp only [lin,← zsmul_eq_mul,map_sum,map_zsmul,Function.comp_apply]

theorem relRank_full (a : Vec m) (x : Vec n) :
    relRank a x = n ↔ ∀ l : Row n, l ≠ 0 → lin l x ∉ Gamma a := by
  have eq := linearIndependent_iff_card_eq_finrank_span
    (R := ℚ) (b := ((Gamma a).mkQ ∘ x))
  rw [Fintype.card_fin,Set.finrank] at eq
  rw [relRank_quotient,eq_comm,← eq,← LinearIndependent.iff_fractionRing ℤ ℚ,
    Fintype.linearIndependent_iff]
  constructor
  · intro hi l hl h
    exact hl (funext (hi l ((row_mod_gamma a x l).2 h)))
  · intro h l he i
    by_cases hl : l = 0
    · rw [hl]; rfl
    exact (h l hl ((row_mod_gamma a x l).1 he)).elim

theorem gamma_coeff {a : Vec m} {c : ℂ} (hc : c ∈ Gamma a) :
    c ∈ range (algebraMap (coeffField a) ℂ) := by
  have h : c ∈ pairField a := by
    induction hc using Submodule.span_induction with
    | mem x hx => exact IntermediateField.subset_adjoin ℚ _ (Or.inl hx)
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul q x _ hx => exact (pairField a).toSubalgebra.smul_mem hx q
  exact ⟨algebraMap (pairField a) (coeffField a) ⟨c,h⟩,rfl⟩

theorem L3.extend_finite (hl : L3) (D : Set ℂ) (hd : D.Finite) :
    ∃ n, ∃ a : Vec n, stable3 a ∧ D ⊆ Gamma a := by
  classical
  let := hd.fintype
  let e := Fintype.equivFin D
  let u : Vec (Fintype.card D) := fun i => (e.symm i).val
  obtain ⟨n,b,hb⟩ := hl _ u
  refine ⟨_,Fin.append u b,hb,?_⟩
  intro z hz
  apply Submodule.subset_span
  rw [append_range]
  exact Or.inl ⟨e ⟨z,hz⟩,by simp [u]⟩

end EAC.Theorem2A
end
