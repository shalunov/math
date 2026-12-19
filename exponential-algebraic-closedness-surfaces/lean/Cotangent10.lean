module
public import Relative10
@[expose] public section
noncomputable section
open Set Cardinal
namespace EAC.ResultI.Count.HP.Path
namespace Forms
variable {K : Type} [Field K] [Algebra ℂ K]
  {M : Type} [AddCommGroup M] [Module ℂ M] [Module K M]

open Polynomial in
theorem differentiate_poly {A : Subalgebra ℂ K} (D : Derivation ℂ K M)
    (h : ∀ z ∈ A, D z = 0) (x : K) (p : Polynomial A) :
    D (aeval x p) = aeval x (derivative p) • D x := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,derivative_C,map_zero,zero_smul]
    exact h _ a.property
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add,add_smul]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,
      map_add, map_mul (aeval x) _ X, map_mul (aeval x) _ X, aeval_X,Derivation.leibniz,
      ih,add_smul,mul_smul,smul_comm (aeval x (derivative _)),add_comm]

open Polynomial in
theorem kill_algebraic [CharZero K] (D : Derivation ℂ K M) (T : Set K) (h : ∀ z ∈ T, D z = 0)
    {x : K} (hx : x ∈ (geom K).closure T) : D x = 0 := by
  classical
  let A := Algebra.adjoin ℂ T
  have hz : ∀ z ∈ A, D z = 0 := by
    have he : EqOn D (0 : Derivation ℂ K M) T := fun z h' => h z h'
    exact fun _ h' => Derivation.eqOn_adjoin he h'
  rw [geom,AlgebraicIndependent.matroid_closure_eq] at hx
  obtain ⟨p,hp,he⟩ := (Subalgebra.mem_algebraicClosure A K).mp hx
  have ex : ∃ n : ℕ, ∃ q : Polynomial A, q ≠ 0 ∧ aeval x q = 0 ∧ q.natDegree = n :=
    ⟨_,p,hp,he,rfl⟩
  obtain ⟨q,hq,heq,hmin⟩ := Nat.find_spec ex
  have hn : q.natDegree ≠ 0 := by
    intro h0
    obtain ⟨a,rfl⟩ := natDegree_eq_zero.mp h0
    rw [aeval_C] at heq
    have hh : a = 0 := Subtype.ext heq
    exact hq (by rw [hh,map_zero])
  have hne : derivative q ≠ 0 := by
    intro h0
    let u := A.val.toRingHom
    have hh : derivative (q.map u) = 0 := by rw [derivative_map,h0,Polynomial.map_zero]
    apply hn
    rw [← natDegree_map_eq_of_injective (show Function.Injective u from Subtype.val_injective)]
    exact derivative_eq_zero.mp hh
  have hr : aeval x (derivative q) ≠ 0 := fun e =>
    (natDegree_derivative_lt hn).not_ge (hmin.le.trans (Nat.find_min' ex ⟨_,hne,e,rfl⟩))
  have hh := differentiate_poly (A := A) D hz x q
  rw [heq,map_zero] at hh
  exact (smul_eq_zero.mp hh.symm).resolve_left hr

abbrev Test (K : Type) [Field K] [Algebra ℂ K] := Derivation ℂ K K
abbrev FormsOn (K : Type) [Field K] [Algebra ℂ K] := Test K → K

def d (K : Type) [Field K] [Algebra ℂ K] : Derivation ℂ K (FormsOn K) :=
  Derivation.mk' { toFun := fun x δ => δ x
                   map_add' := fun x y => funext fun δ => map_add δ x y
                   map_smul' := fun c x => funext fun δ => δ.map_smul c x }
    (fun x y => funext fun δ => δ.leibniz x y)

theorem d_span [CharZero K] (T : Set K) {x : K} (hx : x ∈ (geom K).closure T) :
    d K x ∈ Submodule.span K (d K '' T) := by
  let S := Submodule.span K (d K '' T)
  have hk : ∀ z ∈ T, (S.mkQ.compDer (d K)) z = 0 :=
    fun z hz => (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨z,hz,rfl⟩)
  exact (Submodule.Quotient.mk_eq_zero S).mp (kill_algebraic _ T hk hx)

theorem from_forms [CharZero K] {ι : Type} {z : ι → K} {m : ℕ} {v : Fin m → FormsOn K}
    (hi : LinearIndependent K v)
    (hs : ∀ i, v i ∈ Submodule.span K (d K '' range z)) :
    ∃ t : Fin m → ι, AlgebraicIndependent ℂ (fun i => z (t i)) := by
  obtain ⟨B,hB⟩ := (geom K).exists_isBasis (range z) (by simp [geom])
  have le : Submodule.span K (d K '' range z) ≤ Submodule.span K (d K '' B) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact d_span B (hB.subset_closure hx)
  have hr := (hi.codRestrict _ (fun i => le (hs i))).cardinal_le_rank.trans
    ((rank_span_le _).trans mk_image_le)
  obtain ⟨u⟩ := (Cardinal.le_def _ _).mp hr
  choose t ht using fun i => (show ∃ j, z j = (u i).val from hB.subset (u i).property)
  refine ⟨t,?_⟩
  simp_rw [ht]
  exact (show AlgebraicIndependent ℂ ((↑) : B → K) from hB.indep).comp u u.injective
end Forms
end EAC.ResultI.Count.HP.Path
end
