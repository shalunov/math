module
public import Project10
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Path
variable {a : ℝ} [Tame] {n : ℕ}

/-- The residue at t = 0 after a finite trace. Only the finitely
many displayed values of the complex-linear functional are needed.
No independence condition on y or differential identity is assumed. -/
def ResidueAt (a : ℝ) :=
  ∀ (t z : H a), Transcendental ℂ t →
    ∀ (n : ℕ) (y : Fin n → H a), (∀ i, y i ≠ 0) →
    ∃ (δ : Forms.Test (H a)) (ρ : H a →ₗ[ℂ] ℂ), δ t = 1 ∧
      ρ (t⁻¹) ≠ 0 ∧ ρ (δ z) = 0 ∧ ∀ i, ∃ m : ℤ, ρ (δ (y i) / y i) = m

def FiniteResidues : Prop := ∀ [Tame], ∀ a : ℝ, a ∈ Ioo (0:ℝ) 1 → ResidueAt a

omit [Tame] in
theorem integer_test (s : Fin n → ℂ) (j : Fin n) (hj : s j ≠ 0) :
    ∃ b : Row n, b ≠ 0 ∧ ∀ m : Row n, (∑ i, m i • s i) = 0 → (∑ i, b i * m i) = 0 := by
  classical
  let N := Submodule.span ℤ (range s)
  let : Module.Finite ℤ N := Module.Finite.iff_fg.mpr (Submodule.fg_span (finite_range s))
  let B := Module.finBasis ℤ N
  let v : Fin n → N := fun i => ⟨s i,Submodule.subset_span (mem_range_self i)⟩
  obtain ⟨k,hk⟩ : ∃ k, B.repr (v j) k ≠ 0 := by
    by_contra! h
    have hv : v j = 0 := B.repr.injective (by ext i; simp [h])
    exact hj (congrArg Subtype.val hv)
  let b := fun i => B.repr (v i) k
  refine ⟨b,fun h => hk (congrFun h j),fun m hm => ?_⟩
  have hz : ∑ i, m i • v i = 0 := by
    apply Subtype.ext
    change N.subtype (∑ i, m i • v i) = 0
    simpa only [map_sum,map_zsmul] using (show (∑ i, m i • N.subtype (v i)) = 0 from hm)
  have he := congrArg (B.coord k) hz
  rw [map_sum,map_zero] at he
  refine (Finset.sum_congr rfl (fun i _ => ?_)).trans he
  rw [map_zsmul,smul_eq_mul,mul_comm]
  rfl

theorem dlog_product (δ : Forms.Test (H a)) (y : Fin n → H a) (hy : ∀ i, y i ≠ 0)
    (b : Row n) :
    δ (power b y) / power b y = ∑ i, b i • (δ (y i) / y i) := by
  classical
  unfold power
  suffices ∀ s : Finset (Fin n), δ (∏ i ∈ s, y i ^ b i) / (∏ i ∈ s, y i ^ b i) =
      ∑ i ∈ s, b i • (δ (y i) / y i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp : (∏ j ∈ s, y j ^ b j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hy j)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ← ih,Derivation.leibniz,Derivation.leibniz_zpow]
    simp only [smul_eq_mul,zsmul_eq_mul,zpow_sub₀ (hy i),zpow_one]
    field_simp [hy i]
    ring

theorem rosenlicht_of_residue (hr : ResidueAt a) : RosenlichtAt a := by
  intro n y hy hi s z h j
  by_contra hj
  obtain ⟨b,hb,ht⟩ := integer_test s j hj
  have tr : Transcendental ℂ (power b y) := by
    apply transc
    exact fun he => hb (hi b ((constants_exact _).mp he))
  obtain ⟨δ,ρ,hd,hp,hz,hv⟩ := hr _ z tr n y hy
  choose m hm using hv
  have he := congrArg ρ (h δ)
  simp only [map_sum,← Algebra.smul_def,map_smul,hm,hz,smul_eq_mul] at he
  have hs : (∑ i, m i • s i) = 0 := by
    simp only [zsmul_eq_mul]
    exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans he
  have e := congrArg ρ (dlog_product δ y hy b)
  rw [hd,one_div,map_sum] at e
  apply hp
  rw [e]
  simp only [map_zsmul,hm]
  simp only [zsmul_eq_mul]
  exact_mod_cast ht m hs

omit [Tame] in
theorem log_of_residues (hr : FiniteResidues) : LogIndependence :=
  fun a ha => rosenlicht_of_residue (hr a ha)
end EAC.ResultI.Count.HP.Path
end
