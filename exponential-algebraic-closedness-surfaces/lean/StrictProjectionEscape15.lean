module
public import StrictResidueDetection15
@[expose] public section
noncomputable section
open Set Filter Topology Module
namespace EAC.ResultI.StrictCone
variable {n d : ℕ}

/-- Preserve *all* integer homogeneous equations on one nonzero complex
vector with a single common nonzero integral witness. Hence this applies
to arbitrary families of flats, not just a prescribed finite matrix. -/
theorem integral_signal_of_complex (x : Vec n) (ne : x ≠ 0) :
    ∃ u : Row n, u ≠ 0 ∧ ∀ a : Row n, lin a x = 0 → integerDot a u = 0 := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by by_contra! all; exact ne (funext all)
  let f := Algebra.linearMap ℚ ℂ
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective ℚ ℂ))
  have unit : g 1 = 1 := by simpa [f] using LinearMap.congr_fun hg (1:ℚ)
  let y (k : Fin n) := g (x k / x j)
  have yj : y j = 1 := by rw [show y j = g (x j / x j) from rfl,div_self hj,unit]
  obtain ⟨t,ht⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) y
  choose u hu using ht
  have tn : (t:ℤ) ≠ 0 := nonZeroDivisors.ne_zero t.2
  have den (k : Fin n) : (u k : ℚ) = (t:ℤ) * y k := by simpa [zsmul_eq_mul] using hu k
  refine ⟨u,?_,?_⟩
  · intro h
    have e := den j
    rw [h,yj,mul_one] at e
    exact tn (by exact_mod_cast e.symm)
  · intro a ha
    have sum : (∑ k, (a k:ℚ) * y k) = g (lin a x / x j) := by
      rw [lin,Finset.sum_div,map_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [mul_div_assoc]
      simpa [Rat.smul_def,y] using (g.map_smul (a k:ℚ) (x k / x j)).symm
    have eq : ((integerDot a u : ℤ):ℚ) = (t:ℤ) * ∑ k, (a k:ℚ) * y k := by
      unfold integerDot
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [den]; ring
    rw [sum,ha,zero_div,map_zero,mul_zero] at eq
    exact_mod_cast eq

/-- Regular top flat that avoids a prescribed complex vector x and
simultaneously projects surjectively on a prescribed dominant rational
character block that kills x. Neither rationality of x nor a pre-existing
balanced fan is assumed. -/
theorem regular_avoids_with_projection {V W : Set (Point (d+2))} {R} (fib : FiberModel V R W)
    (x : Vec (d+2)) (nx : x ≠ 0) {k} (P : Rows k (d+2)) (px : integralRows P x=0)
    (dom : Dominant W (fun p => monMap P p.2)) :
    ∃ A : Rows 2 (d+2), Indep A ∧ (RegularFlat W A).Nonempty ∧ integralRows A x ≠ 0 ∧
      ∀ z : Vec (d+2), ∃ v ∈ (integralRows A).ker, integralRows P v = integralRows P z := by
  obtain ⟨u,un,axes⟩ := integral_signal_of_complex x nx
  let T := {a : Row (d+2) | integerDot a u = 0}
  obtain ⟨C,ci,ch⟩ := integer_line_equations u un
  have dim : CharDim W C d := by simpa using fib.defect (d+1) (by omega) (by omega) C ci
  have pin (i : Fin k) : P i ∈ T :=
    axes _ (congrFun ((integralRows_apply P x).symm.trans px) i)
  have high : ¬AtLeast W Prod.snd (d+1) := by simpa using fib.codim.2
  obtain ⟨D,domD,Td,inc⟩ := restricted_character_basis fib.closed fib.irred high T C ch dim P pin dom
  obtain ⟨A,hi,reg,nu,copy⟩ := regular_complement_lines fib.closed fib.irred high D domD u un Td
  refine ⟨A,hi,reg,?_,?_⟩
  · intro h
    apply nu
    rw [integralRows_apply]
    funext i
    rw [show addMap A (liftInteger u) i = (integerDot (A i) u : ℂ) from lin_integer _ _]
    rw [axes _ (congrFun ((integralRows_apply A x).symm.trans h) i)]
    simp
  · intro z
    obtain ⟨v,hv,eq⟩ := copy z
    refine ⟨v,hv,?_⟩
    rw [integralRows_apply,integralRows_apply] at eq ⊢
    funext j
    obtain ⟨i,he⟩ := inc j
    change lin (P j) v = lin (P j) z
    rw [← he]
    exact congrFun eq i

end EAC.ResultI.StrictCone
end
