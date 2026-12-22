module
public import StrictFieldRosenlicht15
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.StrictCone
open Count.HP.Path Count.HP.Path.Forms
variable {K I : Type} [Field K] [Algebra ℂ K] [CharZero K] {n h : ℕ}

/-- Independent logarithms yield independent absolute logarithmic
differentials for *any* characteristic-zero field with joint constants ℂ
and any family of derivations. -/
theorem field_log_forms (D : I → Forms.Test K)
    (constant : ∀ z : K, (∀ i, D i z = 0) ↔ ∃ c : ℂ, z = algebraMap ℂ K c)
    (x y : Fin n → K) (hy : ∀ j, y j ≠ 0) (log : ∀ i j, D i (y j) = y j * D i (x j))
    (lin : ∀ b : Row n, (∀ i, D i (∑ j, (b j : K) * x j) = 0) → b = 0) :
    LinearIndependent K (fun i => Forms.omega (x i) (y i)) := by
  have mult (b : Row n) (hc : ∃ c : ℂ, toricMon b y = algebraMap ℂ K c) : b = 0 := by
    obtain ⟨c,hc⟩ := hc
    apply lin b
    intro i
    have eq := field_dlog_mon (D i) y hy b
    rw [hc,Derivation.map_algebraMap,zero_div] at eq
    simp only [log,mul_div_cancel_left₀ _ (hy _)] at eq
    simpa only [← zsmul_eq_mul,map_sum,map_zsmul] using eq.symm
  by_contra h
  obtain ⟨c,hc,⟨j,hj⟩,hz⟩ := joint_minimal_relation D h
    (fun i j => horizontal (hy j) (log i j))
  choose s hs using fun i => (constant (c i)).mp (hz i)
  let z := ∑ i, algebraMap ℂ K (s i) * x i
  have he (δ : Forms.Test K) : ∑ i, algebraMap ℂ K (s i) * (δ (y i) / y i) = δ z := by
    have H := hc δ
    simp only [Forms.omega,hs,mul_sub,Finset.sum_sub_distrib,sub_eq_zero] at H
    simp only [z,map_sum,Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,mul_zero,add_zero]
    exact H
  have hj' := field_rosenlicht y hy mult s z he j
  exact hj (by rw [hs,hj',map_zero])

/-- Differential Ax over actual complex joint constants, any field and
any family of derivations. Includes h>1; no input Ax/Rosenlicht theorem
or tameness class is used. -/
theorem complex_differential_ax (D : I → Forms.Test K)
    (constant : ∀ z : K, (∀ i, D i z = 0) ↔ ∃ c : ℂ, z = algebraMap ℂ K c)
    (x y : Fin n → K) (hy : ∀ j, y j ≠ 0) (log : ∀ i j, D i (y j) = y j * D i (x j))
    (lin : ∀ b : Row n, (∀ i, D i (∑ j, (b j : K) * x j) = 0) → b = 0)
    (s : Fin h → Fin n) (rank : LinearIndependent K (fun j i => D i (x (s j)))) :
    ∃ t : Fin (n+h) → Coord n, AlgebraicIndependent ℂ (fun j => Sum.elim x y (t j)) := by
  classical
  let L := fun i => Forms.omega (x i) (y i)
  let F := fun j => Forms.d K (x (s j))
  let G : Fin n ⊕ Fin h → FormsOn K := Sum.elim L F
  have hL := field_log_forms D constant x y hy log lin
  have zeroL (i) (j) : L j (D i) = 0 := by
    dsimp [L,Forms.omega]; rw [log,mul_div_cancel_left₀ _ (hy _),sub_self]
  have both : LinearIndependent K G := by
    apply Fintype.linearIndependent_iff.mpr
    intro c H
    rw [Fintype.sum_sum_type] at H
    have reduced : ∑ j, c (Sum.inr j) • (fun i => D i (x (s j))) = 0 := by
      funext i
      have e := congrFun H (D i)
      have FE (j : Fin h) : F j (D i) = D i (x (s j)) := rfl
      simpa only [G,Sum.elim_inl,Sum.elim_inr,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
        FE,zeroL,smul_zero,Finset.sum_const_zero,zero_add,Pi.zero_apply] using e
    have last := Fintype.linearIndependent_iff.mp rank _ reduced
    have first : ∑ j, c (Sum.inl j) • L j = 0 := by
      simpa only [G,Sum.elim_inl,Sum.elim_inr,last,zero_smul,Finset.sum_const_zero,add_zero] using H
    exact fun j => Sum.rec (Fintype.linearIndependent_iff.mp hL _ first) last j
  let e : Fin (n+h) ≃ (Fin n ⊕ Fin h) := finSumFinEquiv.symm
  have independent := both.comp e e.injective
  apply Forms.from_forms (z := Sum.elim x y) independent
  let S := Submodule.span K (Forms.d K '' range (Sum.elim x y))
  have dx (i) : Forms.d K (x i) ∈ S := Submodule.subset_span ⟨_,⟨.inl i,rfl⟩,rfl⟩
  have dy (i) : Forms.d K (y i) ∈ S := Submodule.subset_span ⟨_,⟨.inr i,rfl⟩,rfl⟩
  intro j
  change G (e j) ∈ S
  rcases hj : e j with i|i
  · have eq : L i = (y i)⁻¹ • Forms.d K (y i) - Forms.d K (x i) := by
      funext δ
      change δ (y i) / y i - δ (x i) = (y i)⁻¹ * δ (y i) - δ (x i)
      rw [div_eq_mul_inv,mul_comm]
    change L i ∈ S
    rw [eq]
    exact S.sub_mem (S.smul_mem _ (dy i)) (dx i)
  · exact dx (s i)

end EAC.ResultI.StrictCone
end
