module
public import EACTightDerivations2A

/-!
# Theorem 2A. Integer relations from the existing residue theorem

The published EAC proof of residue_field applies to arbitrary
characteristic-zero field extensions. We use it on one specified
character, keeping all integer orders in a single extension. The
integer test and product rule generalize Residue10 at the public pin.
-/
@[expose] public section
noncomputable section
open Set EAC.ResultI.Count.HP.Path
namespace EAC.Theorem2A

variable {κ F K : Type} [Fintype κ] [Field F] [CharZero F]
  [Field K] [CharZero K] [Algebra F K]

omit [CharZero F] in
theorem test_int {E : Type} [AddCommGroup E] [Module ℚ E]
    (s : κ → E) (j : κ) (hj : s j ≠ 0) :
    ∃ b : κ → ℤ, b j ≠ 0 ∧ (∀ i, s i = 0 → b i = 0) ∧
      ∀ m : κ → ℤ, (∑ i, m i • s i) = 0 → (∑ i, b i * m i) = 0 := by
  classical
  have : Module.IsTorsionFree ℤ E := Module.IsTorsionFree.trans ℚ
  let N := Submodule.span ℤ (range s)
  let : Module.Finite ℤ N := Module.Finite.iff_fg.mpr (Submodule.fg_span (finite_range s))
  let B := Module.finBasis ℤ N
  let v : κ → N := fun i => ⟨s i,Submodule.subset_span (mem_range_self i)⟩
  obtain ⟨k,hk⟩ : ∃ k, B.repr (v j) k ≠ 0 := by
    by_contra! h
    have hv : v j = 0 := B.repr.injective (by ext i; simp [h])
    exact hj (congrArg Subtype.val hv)
  let b := fun i => B.repr (v i) k
  refine ⟨b,hk,?_,?_⟩
  · intro i hi
    have he : v i = 0 := Subtype.ext hi
    simp [b,he]
  intro m hm
  have hz : ∑ i, m i • v i = 0 := by
    apply Subtype.ext
    change N.subtype (∑ i, m i • v i) = 0
    simpa only [map_sum,map_zsmul] using (show (∑ i, m i • N.subtype (v i)) = 0 from hm)
  have he := congrArg (B.coord k) hz
  rw [map_sum,map_zero] at he
  refine (Finset.sum_congr rfl (fun i _ => ?_)).trans he
  rw [map_zsmul,smul_eq_mul,mul_comm]
  rfl

theorem integral_separator (s : κ → F) (j : κ) (A : Submodule ℚ F)
    (hj : s j ∉ A) :
    ∃ b : κ → ℤ, b j ≠ 0 ∧ (∀ i, s i ∈ A → b i = 0) ∧
      ∀ m : κ → ℤ, (∑ i, m i • s i) = 0 → (∑ i, b i * m i) = 0 := by
  have hj' : A.mkQ (s j) ≠ 0 := fun h => hj ((Submodule.Quotient.mk_eq_zero A).mp h)
  obtain ⟨b,hb,hz,h⟩ := test_int (fun i => A.mkQ (s i)) j hj'
  refine ⟨b,hb,fun i hi => hz i ((Submodule.Quotient.mk_eq_zero A).mpr hi),?_⟩
  intro m hm
  have hh := congrArg A.mkQ hm
  rw [map_sum,map_zero] at hh
  exact h _ (by simpa only [map_zsmul] using hh)

omit [CharZero F] [CharZero K] in
theorem dlog_zproduct (D : Derivation F K K) (y : κ → K) (hy : ∀ i, y i ≠ 0)
    (b : κ → ℤ) :
    D (∏ i, y i ^ b i) / (∏ i, y i ^ b i) = ∑ i, b i • (D (y i) / y i) := by
  classical
  suffices ∀ s : Finset κ, D (∏ i ∈ s, y i ^ b i) / (∏ i ∈ s, y i ^ b i) =
      ∑ i ∈ s, b i • (D (y i) / y i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp : (∏ j ∈ s, y j ^ b j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hy j)
    rw [Finset.prod_insert hi,Finset.sum_insert hi,← ih,Derivation.leibniz,Derivation.leibniz_zpow]
    simp only [smul_eq_mul,zsmul_eq_mul,zpow_sub₀ (hy i),zpow_one]
    field_simp [hy i]
    ring

theorem relation_residue {y : κ → K} (hy : ∀ i, y i ≠ 0) (s : κ → F)
    (h : ∀ D : Derivation F K K, ∑ i, s i • (D (y i) / y i) = 0)
    (b : κ → ℤ)
    (hb : ∀ m : κ → ℤ, (∑ i, m i • s i) = 0 → (∑ i, b i * m i) = 0) :
    IsAlgebraic F (∏ i, y i ^ b i) := by
  by_contra ht
  let e := Fintype.equivFin κ
  obtain ⟨D,ρ,hd,hp,_,hv⟩ := Residue.residue_field (C := F) _ 0 ht _
    (fun j => y (e.symm j)) (fun _ => hy _)
  have hr (i : κ) : ∃ m : ℤ, ρ (D (y i) / y i) = m := by
    simpa using hv (e i)
  choose m hm using hr
  have he := congrArg ρ (h D)
  simp only [map_sum,map_smul,hm,map_zero,smul_eq_mul] at he
  have hs : (∑ i, m i • s i) = 0 := by
    simp only [zsmul_eq_mul]
    exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans he
  have eq := congrArg ρ (dlog_zproduct D y hy b)
  rw [hd,one_div,map_sum] at eq
  apply hp
  rw [eq]
  simp only [map_zsmul,hm]
  simp only [zsmul_eq_mul]
  exact_mod_cast hb m hs

theorem character_from_log_relation {y : κ → K} (hy : ∀ i, y i ≠ 0) (s : κ → F)
    (h : ∀ D : Derivation F K K, ∑ i, s i • (D (y i) / y i) = 0)
    (j : κ) (A : Submodule ℚ F) (hj : s j ∉ A) :
    ∃ b : κ → ℤ, b j ≠ 0 ∧ (∀ i, s i ∈ A → b i = 0) ∧
      IsAlgebraic F (∏ i, y i ^ b i) := by
  obtain ⟨b,hb,hz,he⟩ := integral_separator s j A hj
  exact ⟨b,hb,hz,relation_residue hy s h b he⟩

end EAC.Theorem2A
end
