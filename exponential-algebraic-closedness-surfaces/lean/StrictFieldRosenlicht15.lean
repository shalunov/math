module
public import StrictSliceSqueeze15
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.StrictCone
open Count.HP.Path Count.HP.Path.Forms
variable {K : Type} [Field K] [Algebra ℂ K] [CharZero K] {n : ℕ}

def toricMon (b : Row n) (y : Fin n → K) := ∏ i, y i ^ b i

theorem toricMon_nz (b : Row n) {y : Fin n → K} (hy : ∀ i, y i ≠ 0) :
    toricMon b y ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (hy i))

theorem field_dlog_mon (δ : Forms.Test K) (y : Fin n → K) (hy : ∀ i, y i ≠ 0)
    (b : Row n) : δ (toricMon b y) / toricMon b y = ∑ i, b i • (δ (y i) / y i) := by
  classical
  unfold toricMon
  suffices ∀ s : Finset (Fin n), δ (∏ i ∈ s, y i ^ b i) / (∏ i ∈ s, y i ^ b i) =
      ∑ i ∈ s, b i • (δ (y i) / y i) from this _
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

/-- Field-general Rosenlicht logarithmic independence modulo exact forms.
This consumes the proved finite trace/residue theorem, not an Ax axiom. -/
theorem field_rosenlicht (y : Fin n → K) (hy : ∀ i, y i ≠ 0)
    (mult : ∀ b : Row n, (∃ c : ℂ, toricMon b y = algebraMap ℂ K c) → b = 0)
    (s : Fin n → ℂ) (z : K)
    (h : ∀ δ : Forms.Test K, ∑ i, algebraMap ℂ K (s i) * (δ (y i)/y i) = δ z) :
    ∀ i, s i = 0 := by
  intro j
  by_contra hj
  obtain ⟨b,hb,ht⟩ := integer_test s j hj
  have tr : Transcendental ℂ (toricMon b y) := by
    intro al
    have hi := al.isIntegral
    have deg := IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hi)
    have eq := minpoly.aeval ℂ (toricMon b y)
    rw [Polynomial.eq_X_add_C_of_degree_eq_one deg,minpoly.monic hi,Polynomial.C_1,one_mul,
      map_add,Polynomial.aeval_X,Polynomial.aeval_C,add_eq_zero_iff_eq_neg] at eq
    exact hb (mult b ⟨_,eq.trans (map_neg _ _).symm⟩)
  obtain ⟨δ,ρ,hd,hp,hz,hv⟩ := Residue.residue_field (toricMon b y) z tr n y hy
  choose m hm using hv
  have he := congrArg ρ (h δ)
  simp only [map_sum,← Algebra.smul_def,map_smul,hm,hz,smul_eq_mul] at he
  have hs : (∑ i, m i • s i) = 0 := by
    simp only [zsmul_eq_mul]
    exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans he
  have e := congrArg ρ (field_dlog_mon δ y hy b)
  rw [hd,one_div,map_sum] at e
  apply hp
  rw [e]
  simp only [map_zsmul,hm]
  simp only [zsmul_eq_mul]
  exact_mod_cast ht m hs

/-- The same normalized minimal relation is horizontal simultaneously for
every derivation, not a different primitive relation per derivation. -/
theorem joint_minimal_relation {I : Type} (D : I → Forms.Test K) {v : Fin n → FormsOn K}
    (h : ¬LinearIndependent K v)
    (hv : ∀ k i δ, D k (v i δ) = v i (bracket (D k) δ)) :
    ∃ c : Fin n → K, relation v c ∧ (∃ i, c i ≠ 0) ∧ ∀ i k, D k (c i) = 0 := by
  classical
  obtain ⟨c,hc,hn⟩ := Fintype.not_linearIndependent_iff.mp h
  have hex : ∃ m : ℕ, ∃ b : Fin n → K, relation v b ∧ (∃ j, b j ≠ 0) ∧ (supp b).card = m := by
    refine ⟨_,c,fun δ => ?_,hn,rfl⟩
    simpa [Finset.sum_apply] using congrFun hc δ
  obtain ⟨b,hb,⟨j,hj⟩,hm⟩ := Nat.find_spec hex
  let a := fun i => (b j)⁻¹ * b i
  have ha : relation v a := by
    intro δ
    simp only [a,mul_assoc,← Finset.mul_sum,hb δ,mul_zero]
  have ha' : a j = 1 := inv_mul_cancel₀ hj
  refine ⟨a,ha,⟨j,ha' ▸ one_ne_zero⟩,?_⟩
  intro i k
  by_contra bad
  have less : supp (fun i => D k (a i)) ⊂ supp b := by
    refine ⟨?_,fun h => ?_⟩
    · intro i hi
      rw [supp,Finset.mem_filter] at hi ⊢
      exact ⟨hi.1,fun hb => hi.2 (by simp [a,hb])⟩
    have := h (show j ∈ supp b from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    exact (Finset.mem_filter.mp this).2 (by change D k (a j) = 0; rw [ha',Derivation.map_one_eq_zero])
  exact (Finset.card_lt_card less).not_ge (hm.le.trans
    (Nat.find_min' hex ⟨_,ha.diff (hv k),⟨i,bad⟩,rfl⟩))

end EAC.ResultI.StrictCone
end
