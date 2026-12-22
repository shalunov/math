module
public import StrictSlopeContact14
@[expose] public section
noncomputable section
open Set Module
namespace EAC.ResultI.StrictCone
variable {n k : ℕ}

theorem extend_row_independent (A : Rows k n) (ind : Indep A) (a : Row n)
    (u : Vec n) (zero : addMap A u = 0) (nz : lin a u ≠ 0) : Indep (Fin.cons a A : Rows (k+1) n) := by
  intro y
  obtain ⟨x,he⟩ := ind (Fin.tail y)
  let z := x + ((y 0-lin a x)/lin a u) • u
  have coord (b : Row n) : lin b z = lin b x + ((y 0-lin a x)/lin a u) * lin b u := by
    simp only [z,lin,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨z,funext fun i => ?_⟩
  cases i using Fin.cases with
  | zero =>
    change lin a z = y 0
    rw [coord]; field_simp; ring
  | succ i =>
    change lin (A i) z = y i.succ
    rw [coord,show lin (A i) u=0 from congrFun zero i,mul_zero,add_zero]
    exact congrFun he i

/-- A maximal system of independent integral equations for H captures
every integral equation of H without choosing a basis over the reals. -/
theorem rational_envelope (H : Submodule ℂ (Vec n)) :
    ∃ r, ∃ P : Rows r n, Indep P ∧ H ≤ (integralRows P).ker ∧
      ∀ a : Row n, (∀ x ∈ H, lin a x = 0) → ∀ z ∈ (integralRows P).ker, lin a z = 0 := by
  classical
  let p (r : ℕ) := ∃ P : Rows r n, Indep P ∧ H ≤ (integralRows P).ker
  have seed : p 0 := ⟨0,fun y => ⟨0,Subsingleton.elim _ _⟩,fun x _ => Subsingleton.elim _ _⟩
  let r := Nat.findGreatest p n
  have has : p r := Nat.findGreatest_spec (Nat.zero_le n) seed
  obtain ⟨P,hi,inside⟩ := has
  refine ⟨r,P,hi,inside,fun a ha z hz => ?_⟩
  by_contra hn
  let C : Rows (r+1) n := Fin.cons a P
  have ic := extend_row_independent P hi a z ((integralRows_apply P z).symm.trans hz) hn
  have larger : p (r+1) := ⟨C,ic,fun x hx => (integralRows_apply C x).trans (funext fun i => by
    cases i using Fin.cases with
    | zero => exact ha x hx
    | succ j => exact congrFun ((integralRows_apply P x).symm.trans (inside hx)) j)⟩
  have eq := complex_ker_dim ic
  have le : r+1 ≤ n := by omega
  have impossible : r+1 ≤ r := Nat.le_findGreatest le larger
  omega

/-- A rational line has a full independent integral system of equations;
the explicit rows avoid Smith-normal-form or saturation assumptions. -/
theorem integer_line_equations {m : ℕ} (u : Row (m+1)) (un : u ≠ 0) :
    ∃ C : Rows m (m+1), Indep C ∧ ∀ i, integerDot (C i) u = 0 := by
  classical
  obtain ⟨p,hp⟩ : ∃ p, u p ≠ 0 := by by_contra! all; exact un (funext all)
  let C : Rows m (m+1) := fun i j => (if j=p.succAbove i then u p else 0) -
      (if j=p then u (p.succAbove i) else 0)
  have form {K : Type} [Field K] [CharZero K] (z : Fin (m+1) → K) (i : Fin m) :
      (∑ j, ((C i j : ℤ):K)*z j) = (u p:K)*z (p.succAbove i) - (u (p.succAbove i):K)*z p := by
    simp [C,sub_mul,Finset.sum_sub_distrib,ite_mul]
  refine ⟨C,?_,fun i => ?_⟩
  · intro y
    let z : Vec (m+1) := p.insertNth (0:ℂ) (fun i => y i/(u p:ℂ))
    refine ⟨z,funext fun i => ?_⟩
    change (∑ j, (C i j:ℂ)*z j) = y i
    have nz : (u p:ℂ) ≠ 0 := by exact_mod_cast hp
    rw [form]
    simp [z]
    field_simp
  · have h := form (K := ℚ) (fun j => (u j:ℚ)) i
    have eq : (∑ j, (C i j:ℚ)*(u j:ℚ)) = 0 := h.trans (by ring)
    exact_mod_cast eq

end EAC.ResultI.StrictCone
end
