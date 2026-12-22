module
public import WeightedLeafCurve16
public import Transfer11
@[expose] public section
noncomputable section
open Set Algebra Cardinal
namespace EAC.ResultI.Weighted15.Leaf16.First
variable {F K:Type} [Field F] [Field K] [Algebra F K] [CharZero F] [CharZero K]
open Polynomial in
theorem differentiate_poly {A : Subalgebra F K} (D : Derivation F K K)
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
theorem kill_algebraic (D : Derivation F K K) (T : Set K) (h : ∀ z ∈ T, D z = 0)
    {x : K} (hx : IsAlgebraic (Algebra.adjoin F T) x) : D x = 0 := by
  classical
  let A := Algebra.adjoin F T
  have hz : ∀ z ∈ A, D z = 0 := by
    have he : EqOn D (0 : Derivation F K K) T := fun z h' => h z h'
    exact fun _ h' => Derivation.eqOn_adjoin he h'
  obtain ⟨p,hp,he⟩ := hx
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


theorem ext_on_parameter (degree:trdeg F K≤1)(x:K)(tr:Transcendental F x)
    (D E:Derivation F K K)(agree:D x=E x):D=E:=by
  let u:Unit→K:=fun _=>x
  have ai:AlgebraicIndependent F u:=algebraicIndependent_unique_type_iff.mpr tr
  have basis:=ai.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using degree)
  haveI:=basis.isAlgebraic
  ext z
  apply sub_eq_zero.mp
  exact kill_algebraic (D-E) (range u) (fun y ⟨i,e⟩=>e ▸ sub_eq_zero.mpr agree) (Algebra.IsAlgebraic.isAlgebraic z)

theorem rank_one_log_obstruction (degree:trdeg F K≤1)(u:K)(tr:Transcendental F u)(D:Derivation F K K)(one:D u=1)
    (z c:K)(cn:c≠0)(tz:Transcendental F z):D c≠c*D z:=by
  intro eq
  by_cases tc:Transcendental F c
  · obtain ⟨E,ρ,ec,inv,ez,_⟩:=Count.HP.Path.Residue.residue_field c z tc 0 (fun _=>1) (fun _=>one_ne_zero)
    have unique:E=(E u) • D:=ext_on_parameter degree u tr E _ (by simp [Derivation.smul_apply,one])
    have chain:E c=c*E z:=by
      conv_lhs=>rw [unique];rfl
      nth_rw 2 [unique];simp only [Derivation.smul_apply,smul_eq_mul,eq];ring
    apply inv
    have ci:c≠0:=fun q=>tc (q ▸ isAlgebraic_zero)
    have dz:E z=c⁻¹:=by rw [ec] at chain;field_simp [ci];linear_combination -chain
    rw [←dz,ez]
  · have ac:IsAlgebraic F c:=not_not.mp tc
    have dc:D c=0:=kill_algebraic D ∅ (by simp)
      (IsIntegral.tower_top (A:=Algebra.adjoin F (∅:Set K)) ac.isIntegral).isAlgebraic
    have dz:D z=0:=by rw [dc] at eq;exact (mul_eq_zero.mp eq.symm).resolve_left cn
    have hz:=ext_on_parameter degree z tz D 0 dz
    simp [hz] at one

end EAC.ResultI.Weighted15.Leaf16.First
end



